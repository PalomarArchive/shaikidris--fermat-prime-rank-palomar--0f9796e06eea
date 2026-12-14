module
public import PrimeOrdinaryBrokenBoundary
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace PrimeShifts
open Finset Real
open ArithmeticFunction hiding log
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

theorem ordinary_mangoldt_eq_psi (x : ℕ) :
    ordinaryMangoldtSum x = Chebyshev.psi x := by
  unfold ordinaryMangoldtSum Chebyshev.psi
  rw [Nat.floor_natCast, show Ioc 0 x = Icc 1 x by ext; simp; omega]

/-- Truncated explicit formula at a selected height for each endpoint.
The height may depend on x. This estimate needs no RH hypothesis. -/
theorem ordinary_mangoldt_explicit_formula :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℕ), 2 < x → ∀ H : ℝ, 2 ≤ H → H ≤ x →
      ∃ T : ℝ, H ≤ T ∧ T ≤ H+1 ∧
      ‖(Chebyshev.psi x : ℂ) - (x:ℂ) +
        (∑ p ∈ ordinaryCriticalZeroIndices T,
          (x : ℂ)^(Complex.Hadamard.divisorZeroIndex₀_val p) /
            Complex.Hadamard.divisorZeroIndex₀_val p)‖ ≤ K * ((x:ℝ)/H * Real.log x ^ 2) := by
  obtain ⟨K,hK,hB⟩ := ordinary_broken_boundary_bound
  obtain ⟨C,hC,hP⟩ := ordinary_mangoldt_perron_contour_bound
  let V := logDeriv riemannZeta 0
  refine ⟨K+4*C+‖V‖+1,by positivity,?_⟩
  intro x hx H hh hh'
  obtain ⟨T,hT,hT',hb,hbnd⟩ := hB x hx H hh hh'
  refine ⟨T,hT,hT',?_⟩
  have h0 : 0 < H := by linarith
  have ht : 0 < T := by linarith
  have hx' : (3:ℝ) ≤ x := by exact_mod_cast (show 3 ≤ x by omega)
  have hl := one_le_log_natCast hx
  have hl0 : 0 < Real.log x := by linarith
  have hq : 1 ≤ (x:ℝ)/H := (one_le_div h0).mpr hh'
  let M := (x:ℝ)/H * Real.log x ^ 2
  let Z := ∑ p ∈ ordinaryCriticalZeroIndices T,
    (x : ℂ)^(Complex.Hadamard.divisorZeroIndex₀_val p) / Complex.Hadamard.divisorZeroIndex₀_val p
  let R := explicitFormulaBrokenBoundaryIntegral
    (fun s : ℂ => logDeriv riemannZeta s * (-((x:ℂ)^s/s))) (1/2) (optimizedPerronLine x) T
  let y : ℂ := Chebyshev.psi x
  let a := (1 / 2 : ℂ) * (vonMangoldt x : ℂ)
  let E := (-V + (x:ℂ) - Z + R) - (y - a)
  have he : ‖E‖ ≤ 4 * C * M := by
    have hp := hP x hx (1/2) T (by norm_num) (by norm_num) ht hb
    rw [ordinary_mangoldt_eq_psi] at hp
    have hlog := ordinary_log_scale hx (t := 2 * (x:ℝ)) (by linarith) (by nlinarith)
    have hl' := hlog.1
    refine hp.trans ?_
    calc
      _ ≤ C * ((x:ℝ) * (2*Real.log x)^2 / H) := by gcongr; exact hlog.2
      _ = 4*C*M := by dsimp [M]; ring
  have hm : Real.log x ≤ M :=
    le_trans (by nlinarith : Real.log x ≤ Real.log x ^ 2)
      (le_mul_of_one_le_left (sq_nonneg _) hq)
  have hV : ‖V‖ ≤ ‖V‖ * M := le_mul_of_one_le_right (norm_nonneg _) (hl.trans hm)
  have ha : ‖a‖ ≤ M := by
    unfold a
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    refine (mul_le_of_le_one_left vonMangoldt_nonneg ?_).trans (vonMangoldt_le_log.trans hm)
    norm_num
  have hi : y - (x:ℂ) + Z = R - E - V + a := by dsimp [E]; ring
  change ‖y - (x:ℂ) + Z‖ ≤ _
  rw [hi]
  have hR : ‖R‖ ≤ K * M := hbnd
  refine (norm_add_le _ _).trans (le_trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hR he)) hV)) ha) ?_)
  exact le_of_eq (by dsimp [M]; ring)

end PrimeShifts
