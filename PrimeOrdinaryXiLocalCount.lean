module
public import PrimeOrdinaryXiZeroSumBound
public import BombieriVinogradov.Helpers.ComplexAnalysis.ReciprocalVerticalKernel

@[expose] public section

namespace PrimeShifts
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- A logarithmic bound for any finite multiplicity-indexed set of xi zeros
in an open unit height window. -/
theorem exists_xi_zero_local_finset_card_le_log :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (T : ℝ) (F : Finset RiemannXiDivisorZeroIndex),
      (∀ p ∈ F, |T - (riemannXiDivisorZeroValue p).im| < 1) →
      (F.card : ℝ) ≤ 8 * (B + D * Real.log (|T| + 2)) := by
  obtain ⟨B,D,hB,hD,hbound⟩ := exists_riemannXi_zero_sum_re_le_log
  refine ⟨B,D,hB,hD,?_⟩
  intro T F hF
  let s : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
  let f : RiemannXiDivisorZeroIndex → ℝ := fun p =>
    (1 / (s - riemannXiDivisorZeroValue p) + 1 / riemannXiDivisorZeroValue p).re
  have hs : 1 < s.re := by simp [s,Complex.mul_re]
  have haway : ∀ p : RiemannXiDivisorZeroIndex, s ≠ riemannXiDivisorZeroValue p := by
    intro p he
    have hstrip := (riemannXiDivisorZeroValue_re_mem_Ioo p).2
    rw [← he] at hstrip
    linarith
  have hComplexSum := summable_riemannXi_logDerivTerms_divisorZeroIndex₀ haway
  have hsum : Summable f := by
    simpa [f] using Complex.reCLM.summable hComplexSum
  have hnonneg : ∀ p, 0 ≤ f p := by
    intro p
    exact riemannXi_logDerivTerm_re_nonneg hs p
  have hpoint : ∀ p ∈ F, (1 : ℝ) / 8 ≤ f p := by
    intro p hp
    let ρ := riemannXiDivisorZeroValue p
    have hstrip := riemannXiDivisorZeroValue_re_mem_Ioo p
    have hkernel := BombieriVinogradov.ComplexAnalysis.one_div_vertical_gap_sq_le_zeroKernel_re
      (T := T) hstrip.1 hstrip.2
    have hheight := hF p hp
    have hsquare : (T - ρ.im)^2 < 1 := by
      have hh : |T - ρ.im| < |(1 : ℝ)| := by simpa [ρ] using hheight
      have hh2 := (sq_lt_sq).2 hh
      simpa using hh2
    have hweight : (1 : ℝ)/2 ≤ 1 / (1 + (T - ρ.im)^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have hbase : (1 : ℝ)/8 ≤ (1 / (s - ρ)).re := by
      have heq : 1 / (4 * (1 + (T - ρ.im)^2)) =
          (1 / 4 : ℝ) * (1 / (1 + (T - ρ.im)^2)) := by
        have hp0 : 1 + (T - ρ.im)^2 ≠ 0 := ne_of_gt (by positivity)
        field_simp
      change 1 / (4 * (1 + (T - ρ.im)^2)) ≤ (1 / (s - ρ)).re at hkernel
      rw [heq] at hkernel
      linarith
    have hsecond : 0 ≤ (1 / ρ).re := by
      rw [one_div, Complex.inv_re]
      exact div_nonneg hstrip.1.le (Complex.normSq_nonneg ρ)
    change (1 : ℝ)/8 ≤ (1 / (s - ρ)).re + (1 / ρ).re
    linarith
  have hcard : (F.card : ℝ) / 8 ≤ ∑ p ∈ F, f p := by
    calc
      (F.card : ℝ) / 8 = ∑ p ∈ F, (1 : ℝ) / 8 := by simp [div_eq_mul_inv]
      _ ≤ ∑ p ∈ F, f p := Finset.sum_le_sum hpoint
  have hle : (∑ p ∈ F, f p) ≤ ∑' p, f p :=
    Summable.sum_le_tsum F (fun p _ => hnonneg p) hsum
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
  linarith

#print axioms exists_xi_zero_local_finset_card_le_log
end PrimeShifts
