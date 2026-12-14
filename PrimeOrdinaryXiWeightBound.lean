module
public import PrimeOrdinaryXiLocalCount

@[expose] public section

namespace PrimeShifts
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- The standard vertical-gap weight of all multiplicity-indexed xi zeros
is summable and bounded logarithmically, without RH. -/
theorem exists_xi_zero_vertical_weight_le_log :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ T : ℝ,
      Summable (fun p : RiemannXiDivisorZeroIndex =>
        1 / (1 + (T - (riemannXiDivisorZeroValue p).im)^2)) ∧
      (∑' p : RiemannXiDivisorZeroIndex,
        1 / (1 + (T - (riemannXiDivisorZeroValue p).im)^2)) ≤
          4 * (B + D * Real.log (|T| + 2)) := by
  obtain ⟨B,D,hB,hD,hbound⟩ := exists_riemannXi_zero_sum_re_le_log
  refine ⟨B,D,hB,hD,?_⟩
  intro T
  let s : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
  let f : RiemannXiDivisorZeroIndex → ℝ := fun p =>
    (1 / (s - riemannXiDivisorZeroValue p) + 1 / riemannXiDivisorZeroValue p).re
  let w : RiemannXiDivisorZeroIndex → ℝ := fun p =>
    1 / (1 + (T - (riemannXiDivisorZeroValue p).im)^2)
  have hs : 1 < s.re := by simp [s,Complex.mul_re]
  have haway : ∀ p : RiemannXiDivisorZeroIndex, s ≠ riemannXiDivisorZeroValue p := by
    intro p he
    have hstrip := (riemannXiDivisorZeroValue_re_mem_Ioo p).2
    rw [← he] at hstrip
    linarith
  have hComplexSum := summable_riemannXi_logDerivTerms_divisorZeroIndex₀ haway
  have hsum : Summable f := by simpa [f] using Complex.reCLM.summable hComplexSum
  have hweight : ∀ p, 0 ≤ w p := by
    intro p
    dsimp [w]
    positivity
  have hpoint : ∀ p, w p ≤ 4 * f p := by
    intro p
    let ρ := riemannXiDivisorZeroValue p
    have hstrip := riemannXiDivisorZeroValue_re_mem_Ioo p
    have hk := BombieriVinogradov.ComplexAnalysis.one_div_vertical_gap_sq_le_zeroKernel_re
      (T := T) hstrip.1 hstrip.2
    change 1 / (4 * (1 + (T - ρ.im)^2)) ≤ (1 / (s - ρ)).re at hk
    have hsecond : 0 ≤ (1 / ρ).re := by
      rw [one_div, Complex.inv_re]
      exact div_nonneg hstrip.1.le (Complex.normSq_nonneg ρ)
    have heq : 4 * (1 / (4 * (1 + (T - ρ.im)^2))) =
        1 / (1 + (T - ρ.im)^2) := by
      have hn : 1 + (T - ρ.im)^2 ≠ 0 := ne_of_gt (by positivity)
      field_simp
    change 1 / (1 + (T - ρ.im)^2) ≤
      4 * ((1 / (s - ρ)).re + (1 / ρ).re)
    rw [← heq]
    linarith
  have hsummable : Summable w :=
    Summable.of_nonneg_of_le hweight hpoint (hsum.mul_left 4)
  refine ⟨hsummable,?_⟩
  have htotal : (∑' p, w p) ≤ 4 * (∑' p, f p) := by
    calc
      (∑' p, w p) ≤ ∑' p, 4 * f p := hsummable.tsum_le_tsum hpoint (hsum.mul_left 4)
      _ = 4 * (∑' p, f p) := hsum.tsum_mul_left 4
  have htsum : (∑' p, f p) ≤ B + D * Real.log (|T| + 2) := by
    have hh := hbound T
    change (∑' p : RiemannXiDivisorZeroIndex,
      (1 / (s - riemannXiDivisorZeroValue p) + 1 / riemannXiDivisorZeroValue p)).re ≤ _ at hh
    have heq : (∑' p : RiemannXiDivisorZeroIndex,
      (1 / (s - riemannXiDivisorZeroValue p) + 1 / riemannXiDivisorZeroValue p)).re = ∑' p, f p := by
      change Complex.reCLM (∑' p : RiemannXiDivisorZeroIndex,
        (1 / (s - riemannXiDivisorZeroValue p) + 1 / riemannXiDivisorZeroValue p)) = _
      rw [Complex.reCLM.map_tsum hComplexSum]
      rfl
    rw [← heq]
    exact hh
  exact htotal.trans (mul_le_mul_of_nonneg_left htsum (by norm_num))

#print axioms exists_xi_zero_vertical_weight_le_log
end PrimeShifts
