module
public import PrimeOrdinaryXiWeightBound
public import BombieriVinogradov.Helpers.ComplexAnalysis.ReciprocalHorizontalDifference

@[expose] public section

namespace PrimeShifts
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

/-- Far xi-zero reciprocal differences on a horizontal contour side have
summable norms and a logarithmic total bound. -/
theorem exists_xi_far_zero_difference_le_log :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ {T : ℝ} {s : ℂ},
      s.im = T → -(1 : ℝ)/2 ≤ s.re → s.re ≤ 2 →
      Summable (fun p : RiemannXiDivisorZeroIndex =>
        if 1 ≤ |T - (riemannXiDivisorZeroValue p).im| then
          ‖1 / (s - riemannXiDivisorZeroValue p) -
            1 / ((2 : ℂ) + (T : ℂ) * Complex.I - riemannXiDivisorZeroValue p)‖
        else 0) ∧
      (∑' p : RiemannXiDivisorZeroIndex,
        if 1 ≤ |T - (riemannXiDivisorZeroValue p).im| then
          ‖1 / (s - riemannXiDivisorZeroValue p) -
            1 / ((2 : ℂ) + (T : ℂ) * Complex.I - riemannXiDivisorZeroValue p)‖
        else 0) ≤ 24 * (B + D * Real.log (|T| + 2)) := by
  obtain ⟨B,D,hB,hD,hweight⟩ := exists_xi_zero_vertical_weight_le_log
  refine ⟨B,D,hB,hD,?_⟩
  intro T s hs hlo hhi
  let w : RiemannXiDivisorZeroIndex → ℝ := fun p =>
    1 / (1 + (T - (riemannXiDivisorZeroValue p).im)^2)
  let f : RiemannXiDivisorZeroIndex → ℝ := fun p =>
    if 1 ≤ |T - (riemannXiDivisorZeroValue p).im| then
      ‖1 / (s - riemannXiDivisorZeroValue p) -
        1 / ((2 : ℂ) + (T : ℂ) * Complex.I - riemannXiDivisorZeroValue p)‖
    else 0
  have hw : Summable w := (hweight T).1
  have hn : ∀ p, 0 ≤ f p := by
    intro p
    dsimp [f]
    split <;> positivity
  have hp : ∀ p, f p ≤ 6 * w p := by
    intro p
    dsimp [f,w]
    by_cases hh : 1 ≤ |T - (riemannXiDivisorZeroValue p).im|
    · rw [if_pos hh]
      exact BombieriVinogradov.ComplexAnalysis.norm_horizontal_reciprocal_difference_le
        hs hlo hhi hh
    · rw [if_neg hh]
      positivity
  have hf : Summable f := Summable.of_nonneg_of_le hn hp (hw.mul_left 6)
  refine ⟨hf,?_⟩
  have ht : (∑' p, f p) ≤ 6 * (∑' p, w p) := by
    calc
      (∑' p, f p) ≤ ∑' p, 6 * w p := hf.tsum_le_tsum hp (hw.mul_left 6)
      _ = 6 * (∑' p, w p) := hw.tsum_mul_left 6
  have hbound := (hweight T).2
  change (∑' p, f p) ≤ _
  nlinarith

#print axioms exists_xi_far_zero_difference_le_log
end PrimeShifts
