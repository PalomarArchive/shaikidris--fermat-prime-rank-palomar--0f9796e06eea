module
public import PrimeOrdinarySelectedHorizontalBound
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Optimize.Line
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Optimize.Power

@[expose] public section

namespace PrimeShifts
open BombieriVinogradov.SiegelWalfisz
open scoped Classical Interval

/-- Both unnormalized horizontal Perron integrals at one selected pole-free
height satisfy an explicit `O(x log²(H)/T)` estimate. -/
theorem exists_ordinary_horizontal_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ), 2 < x → ∀ H : ℝ, 2 ≤ H →
      ∃ T : ℝ, H ≤ T ∧ T ≤ H+1 ∧
      Disjoint (RectangleBorder (explicitFormulaContourLowerLeft ((1:ℝ)/2) T)
        (explicitFormulaContourUpperRight (optimizedPerronLine x) T))
        {ρ | meromorphicOrderAt
          (fun s : ℂ => logDeriv riemannZeta s * (-((x:ℂ)^s/s))) ρ < 0} ∧
      ∀ t : ℝ, (t=T ∨ t= -T) →
        ‖HIntegral (fun s : ℂ => logDeriv riemannZeta s * (-((x:ℂ)^s/s)))
          (-(1:ℝ)/2) (optimizedPerronLine x) t‖ ≤
        (C*(1+Real.log (H+3))^2 * (3*(x:ℝ)/T)) *
          |optimizedPerronLine x - (-(1:ℝ)/2)| := by
  obtain ⟨C,hC,hselect⟩ := exists_ordinary_selected_horizontal_log_square_bound
  refine ⟨C,hC,?_⟩
  intro x hx H hH
  have hx0 : 0 < x := by omega
  have hc : 1 < optimizedPerronLine x := optimizedPerronLine_gt_one hx
  have hc2 : optimizedPerronLine x ≤ 2 := optimizedPerronLine_le_two hx
  obtain ⟨T,hTH,hTH1,hborder,hpoint⟩ := hselect x hx0 H hH _ hc
  refine ⟨T,hTH,hTH1,hborder,?_⟩
  intro t ht
  have hT : 0 < T := by linarith
  have htAbs : |t| = T := by rcases ht with ht | ht <;> simp [ht,abs_of_pos hT]
  have hinterval : -(1:ℝ)/2 ≤ optimizedPerronLine x := by linarith
  have hxR : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hXnonneg : 0 ≤ (x:ℝ) := Nat.cast_nonneg x
  have hK : 0 ≤ C*(1+Real.log (H+3))^2 := mul_nonneg hC.le (sq_nonneg _)
  unfold HIntegral
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  have hu' : u ∈ Set.Icc (-(1:ℝ)/2) (optimizedPerronLine x) := by
    have huClosed := Set.uIoc_subset_uIcc hu
    simpa [Set.uIcc_of_le hinterval] using huClosed
  let s : ℂ := (u:ℂ) + (t:ℂ)*Complex.I
  have hsre : s.re = u := by simp [s,Complex.mul_re]
  have hsim : s.im = t := by simp [s,Complex.mul_im]
  have hlog := hpoint s t ht hsim (by rw [hsre]; exact hu'.1) (by rw [hsre]; linarith [hu'.2])
  have hpow : ‖(x:ℂ)^s‖ ≤ 3*(x:ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos hx0 s]
    calc
      (x:ℝ)^s.re ≤ (x:ℝ)^optimizedPerronLine x := Real.rpow_le_rpow_of_exponent_le hxR (by rw [hsre]; exact hu'.2)
      _ = (x:ℝ)*Real.exp 1 := rpow_optimizedPerronLine_eq hx
      _ ≤ 3*(x:ℝ) := by nlinarith [Real.exp_one_lt_three.le]
  have hden : T ≤ ‖s‖ := by
    have hh := Complex.abs_im_le_norm s
    rw [hsim,htAbs] at hh
    exact hh
  have hkernel : ‖-((x:ℂ)^s/s)‖ ≤ 3*(x:ℝ)/T := by
    rw [norm_neg,norm_div]
    calc
      ‖(x:ℂ)^s‖ / ‖s‖ ≤ 3*(x:ℝ)/‖s‖ := div_le_div_of_nonneg_right hpow (norm_nonneg s)
      _ ≤ 3*(x:ℝ)/T := div_le_div_of_nonneg_left (by positivity) hT hden
  change ‖logDeriv riemannZeta s * (-((x:ℂ)^s/s))‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul hlog hkernel (norm_nonneg _) hK

#print axioms exists_ordinary_horizontal_integral_bound
end PrimeShifts
