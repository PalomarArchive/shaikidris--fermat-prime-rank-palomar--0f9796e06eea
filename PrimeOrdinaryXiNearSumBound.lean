module
public import PrimeOrdinaryXiNearWindow
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

namespace PrimeShifts
open scoped Classical

/-- A lower bound on complex distance suffices, even at a zero ordinate. -/
theorem exists_xi_near_zero_sum_le_log_div_distance :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (T δ : ℝ) (s : ℂ),
      0 < δ → s.im = T →
      (∀ p : RiemannXiDivisorZeroIndex, δ ≤ ‖s - riemannXiDivisorZeroValue p‖) →
      Summable (fun p : RiemannXiDivisorZeroIndex =>
        if |T - (riemannXiDivisorZeroValue p).im| < 1 then
          1 / (s - riemannXiDivisorZeroValue p) else 0) ∧
      ‖∑' p : RiemannXiDivisorZeroIndex,
        if |T - (riemannXiDivisorZeroValue p).im| < 1 then
          1 / (s - riemannXiDivisorZeroValue p) else 0‖ ≤
        8 * (B + D * Real.log (|T| + 2)) / δ := by
  obtain ⟨B,D,hB,hD,hcount⟩ := exists_xi_near_window_card_le_log
  refine ⟨B,D,hB,hD,?_⟩
  intro T δ s hδ _hs hgap
  let g : RiemannXiDivisorZeroIndex → ℂ := fun p =>
    if |T - (riemannXiDivisorZeroValue p).im| < 1 then
      1 / (s - riemannXiDivisorZeroValue p) else 0
  obtain ⟨hfinite,hcard⟩ := hcount T
  have hsupport : (Function.support g).Finite := by
    apply hfinite.subset
    intro p hp
    change |T - (riemannXiDivisorZeroValue p).im| < 1
    by_contra hn
    apply hp
    simp [g,hn]
  have hsum : Summable g := summable_of_hasFiniteSupport hsupport
  have hpoint : ∀ p, ‖g p‖ ≤ 1 / δ := by
    intro p
    by_cases hp : |T - (riemannXiDivisorZeroValue p).im| < 1
    · have hden := hgap p
      have hh := one_div_le_one_div_of_le hδ hden
      simpa [g,hp,norm_div] using hh
    · simp [g,hp,hδ.le]
  refine ⟨hsum,?_⟩
  have hnorm : ‖∑' p, g p‖ ≤ (xiNearWindow T).ncard * (1/δ) := by
    calc
      ‖∑' p, g p‖ ≤ ∑' p, ‖g p‖ := norm_tsum_le_tsum_norm hsum.norm
      _ = ∑ p ∈ hfinite.toFinset, ‖g p‖ := by
        apply tsum_eq_sum
        intro p hp
        have hn : ¬ |T - (riemannXiDivisorZeroValue p).im| < 1 := by
          intro hh
          apply hp
          exact hfinite.mem_toFinset.mpr hh
        simp [g,hn]
      _ ≤ ∑ _p ∈ hfinite.toFinset, 1/δ := Finset.sum_le_sum (fun p _ => hpoint p)
      _ = (xiNearWindow T).ncard * (1/δ) := by simp [Set.ncard_eq_toFinset_card _ hfinite]
  have hc := mul_le_mul_of_nonneg_right hcard (le_of_lt (one_div_pos.mpr hδ))
  change ‖∑' p, g p‖ ≤ _
  calc
    ‖∑' p, g p‖ ≤ (xiNearWindow T).ncard * (1/δ) := hnorm
    _ ≤ (8 * (B + D * Real.log (|T| + 2))) * (1/δ) := hc
    _ = 8 * (B + D * Real.log (|T| + 2)) / δ := by ring

/-- At a height separated by δ from all xi zero ordinates, the nearby
reciprocal sum is bounded by the logarithmic window count divided by δ. -/
theorem exists_xi_near_zero_sum_le_log_div_gap :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (T δ : ℝ) (s : ℂ),
      0 < δ → s.im = T →
      (∀ p : RiemannXiDivisorZeroIndex, δ ≤ |T - (riemannXiDivisorZeroValue p).im|) →
      Summable (fun p : RiemannXiDivisorZeroIndex =>
        if |T - (riemannXiDivisorZeroValue p).im| < 1 then
          1 / (s - riemannXiDivisorZeroValue p) else 0) ∧
      ‖∑' p : RiemannXiDivisorZeroIndex,
        if |T - (riemannXiDivisorZeroValue p).im| < 1 then
          1 / (s - riemannXiDivisorZeroValue p) else 0‖ ≤
        8 * (B + D * Real.log (|T| + 2)) / δ := by
  obtain ⟨B,D,hB,hD,h⟩ := exists_xi_near_zero_sum_le_log_div_distance
  refine ⟨B,D,hB,hD,?_⟩
  intro T δ s hδ hs hgap
  apply h T δ s hδ hs
  intro p
  apply (hgap p).trans
  simpa [Complex.sub_im,hs] using Complex.abs_im_le_norm (s - riemannXiDivisorZeroValue p)

#print axioms exists_xi_near_zero_sum_le_log_div_gap
end PrimeShifts
