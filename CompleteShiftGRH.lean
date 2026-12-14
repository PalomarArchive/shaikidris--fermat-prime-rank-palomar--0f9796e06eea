module
public import PrimeOrdinaryExplicitBound
public import PrimeOrdinaryGRHZeroSum
public import CompleteGRHReduction

@[expose] public section

/-!
# Complete coverage under the Dirichlet generalized Riemann hypothesis

The conductor-one case uses the ordinary explicit formula at H=x.
All other primitive conductors are covered by the character formula.
No prime-count estimate appears as an additional hypothesis.
-/

namespace PrimeShifts
open Real Filter Finset
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

theorem ordinaryChebyshevSqrtEstimate_of_critical_line (hg : OrdinaryCriticalLine) :
    OrdinaryChebyshevSqrtEstimate := by
  obtain ⟨K,hK,hf⟩ := ordinary_mangoldt_explicit_formula
  obtain ⟨B,D,hB,hD,hz⟩ := ordinary_zero_sum_of_critical_line hg
  refine ⟨K + 192*(B+2*D),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (2:ℕ)] with x hx
  have hx' : (3:ℝ) ≤ x := by exact_mod_cast (show 3 ≤ x by omega)
  have hx0 : 0 < (x:ℝ) := by linarith
  obtain ⟨T,hT,hT',h⟩ := hf x hx x (by linarith) le_rfl
  have hl := one_le_log_natCast hx
  have hl0 : 0 < log x := by linarith
  have hs : 1 ≤ √(x:ℝ) := (le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have h1 := ordinary_log_scale hx (t := (x:ℝ)+1) (by linarith) (by nlinarith)
  have h3 := ordinary_log_scale hx (t := (x:ℝ)+3) (by linarith) (by nlinarith)
  have h1' : 1 + log ((x:ℝ)+1) ≤ 3 * log x := by linarith [h1.2]
  have hB' := le_mul_of_one_le_right hB.le hl
  let Z := ∑ p ∈ ordinaryCriticalZeroIndices T,
    (x : ℂ)^(Complex.Hadamard.divisorZeroIndex₀_val p) / Complex.Hadamard.divisorZeroIndex₀_val p
  have hz' : ‖Z‖ ≤ 192*(B+2*D) * √(x:ℝ) * log x ^ 2 := by
    refine (hz x (by omega) T hT').trans ?_
    have hl1 := h1.1
    have hl3 := h3.1
    calc
      _ ≤ 64*(B * log x + D * (2 * log x)) * √(x:ℝ) * (3 * log x) := by
        gcongr
        exact h3.2
      _ = _ := by ring
  let y : ℂ := (Chebyshev.psi x : ℂ) - (x:ℂ)
  have hy : ‖y + Z‖ ≤ K * √(x:ℝ) * log x ^ 2 := by
    rw [div_self hx0.ne',one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hK.le hs) (sq_nonneg _))
  have ht := (norm_sub_le (y + Z) Z).trans (add_le_add hy hz')
  rw [add_sub_cancel_right,← add_mul,← add_mul] at ht
  dsimp [y] at ht
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at ht
  exact ht

theorem ordinaryChebyshevSqrtEstimate_rh (h : RiemannHypothesis) :
    OrdinaryChebyshevSqrtEstimate :=
  ordinaryChebyshevSqrtEstimate_of_critical_line (ordinaryCriticalLine_of_rh h)

theorem ordinaryChebyshevSqrtEstimate_grh (hg : DirichletGRH) :
    OrdinaryChebyshevSqrtEstimate :=
  ordinaryChebyshevSqrtEstimate_of_critical_line (ordinaryCriticalLine_of_grh hg)

theorem completeProgressionEstimate_grh (hg : DirichletGRH) : CompleteProgressionEstimate :=
  completeProgressionEstimate_of_grh_ordinary hg (ordinaryChebyshevSqrtEstimate_grh hg)

/-- Theorem 2(b). Every source coprime to W has an in-block target.
Admissibility excludes the zero shift, so each target differs from its source. -/
theorem complete_cover_grh (hg : DirichletGRH)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
      ∀ Y : ℝ, ((completeMultiplier X*w:ℕ):ℝ) ≤ Y → Y ≤ X →
        ∃ H : Finset ℤ, AdmissibleShifts ((completeMultiplier X*w:ℕ):ℝ) H ∧
          (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant) + η) * (log X)^2 / log (log X) ∧
          (∀ n ∈ Ioc ⌊X⌋₊ ⌊X+Y⌋₊, n.Coprime w →
            ∃ h ∈ H, ∃ q ∈ primesInBlock X Y, (n:ℤ)+h = q) ∧
          coveredPrimesInBlock X Y H = primesInBlock X Y :=
  complete_cover_from_progressions (completeProgressionEstimate_grh hg) η hη

/-- Theorem 2(a) at every fixed exponent strictly above one half. -/
theorem complete_power_cover_grh (hg : DirichletGRH)
    (θ η : ℝ) (hθ : 1/2 < θ) (hθ1 : θ ≤ 1) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
      ∃ H : Finset ℤ, AdmissibleShifts ((completeMultiplier X*w:ℕ):ℝ) H ∧
        (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant) + η) * (log X)^2 / log (log X) ∧
        coveredPrimesInBlock X (X^θ) H = primesInBlock X (X^θ) :=
  complete_power_cover_from_progressions (completeProgressionEstimate_grh hg) θ η hθ hθ1 hη

end PrimeShifts
