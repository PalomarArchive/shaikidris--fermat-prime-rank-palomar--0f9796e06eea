module
public import PrimeOrdinaryXiDifference
public import PrimeOrdinaryXiFarZeroBound
public import PrimeOrdinaryXiNearReference
public import PrimeOrdinaryXiNearWindow

@[expose] public section

namespace PrimeShifts
open scoped Classical

/-- The two-point xi reciprocal series differs from its near-target part by
a logarithmically bounded remainder on the horizontal contour strip. -/
theorem exists_xi_difference_remainder_le_log :
    ∃ B D B' D' : ℝ, 0 < B ∧ 0 < D ∧ 0 < B' ∧ 0 < D' ∧
      ∀ {T : ℝ} {s : ℂ}, s.im = T → -(1:ℝ)/2 ≤ s.re → s.re ≤ 2 →
        s ≠ 0 → s ≠ 1 → riemannZeta s ≠ 0 →
      ‖(∑' p : RiemannXiDivisorZeroIndex,
          (1 / (s - riemannXiDivisorZeroValue p) -
            1 / ((2 : ℂ) + (T : ℂ) * Complex.I - riemannXiDivisorZeroValue p))) -
        (∑' p : RiemannXiDivisorZeroIndex,
          if |T - (riemannXiDivisorZeroValue p).im| < 1 then
            1 / (s - riemannXiDivisorZeroValue p) else 0)‖ ≤
      8 * (B + D * Real.log (|T| + 2)) +
        24 * (B' + D' * Real.log (|T| + 2)) := by
  obtain ⟨B,D,hB,hD,hRef⟩ := exists_xi_near_reference_sum_le_log
  obtain ⟨B',D',hB',hD',hFar⟩ := exists_xi_far_zero_difference_le_log
  obtain ⟨_,_,_,_,hWindow⟩ := exists_xi_near_window_card_le_log
  refine ⟨B,D,B',D',hB,hD,hB',hD',?_⟩
  intro T s hs hlo hhi hs0 hs1 hzs
  let w : ℂ := 2 + (T : ℂ) * Complex.I
  have hwre : w.re = 2 := by simp [w,Complex.mul_re]
  have hw0 : w ≠ 0 := by intro h; have hr := congrArg Complex.re h; rw [hwre] at hr; norm_num at hr
  have hw1 : w ≠ 1 := by intro h; have hr := congrArg Complex.re h; rw [hwre] at hr; norm_num at hr
  have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hwre]; norm_num)
  let diff : RiemannXiDivisorZeroIndex → ℂ := fun p =>
    1/(s-riemannXiDivisorZeroValue p) - 1/(w-riemannXiDivisorZeroValue p)
  let near : RiemannXiDivisorZeroIndex → ℂ := fun p =>
    if |T-(riemannXiDivisorZeroValue p).im| < 1 then 1/(s-riemannXiDivisorZeroValue p) else 0
  let ref : RiemannXiDivisorZeroIndex → ℝ := fun p =>
    if |T-(riemannXiDivisorZeroValue p).im| < 1 then ‖1/(w-riemannXiDivisorZeroValue p)‖ else 0
  let far : RiemannXiDivisorZeroIndex → ℝ := fun p =>
    if 1 ≤ |T-(riemannXiDivisorZeroValue p).im| then ‖diff p‖ else 0
  have hd : Summable diff := by
    simpa [diff,w] using (zeta_logDeriv_two_point_xi_difference
      (show -1 < s.re by linarith) hs0 hs1 hzs
      (show -1 < w.re by rw [hwre]; norm_num) hw0 hw1 hzw).1
  have hfinite := (hWindow T).1
  have hsupport : (Function.support near).Finite := by
    apply hfinite.subset
    intro p hp
    change |T-(riemannXiDivisorZeroValue p).im| < 1
    by_contra hn
    exact hp (by simp [near,hn])
  have hn : Summable near := summable_of_hasFiniteSupport hsupport
  have hr : Summable (diff - near) := hd.sub hn
  have hnorm : Summable (fun p => ‖(diff - near) p‖) := hr.norm
  have hsplit : ∀ p, ‖(diff - near) p‖ = ref p + far p := by
    intro p
    by_cases hh : |T-(riemannXiDivisorZeroValue p).im| < 1
    · have hnfar : ¬ 1 ≤ |T-(riemannXiDivisorZeroValue p).im| := not_le_of_gt hh
      simp only [Pi.sub_apply,near,ref,far,if_pos hh,if_neg hnfar,add_zero]
      have heq : diff p - 1/(s-riemannXiDivisorZeroValue p) =
          -(1/(w-riemannXiDivisorZeroValue p)) := by dsimp [diff]; ring
      rw [heq,norm_neg]
    · have hfar : 1 ≤ |T-(riemannXiDivisorZeroValue p).im| := le_of_not_gt hh
      simp [near,ref,far,hh,hfar]
  have hRefNonneg : ∀ p, 0 ≤ ref p := by intro p; dsimp [ref]; split <;> positivity
  have hFarNonneg : ∀ p, 0 ≤ far p := by intro p; dsimp [far]; split <;> positivity
  have hRefLe : ∀ p, ref p ≤ ‖(diff-near) p‖ := by
    intro p
    rw [hsplit]
    exact le_add_of_nonneg_right (hFarNonneg p)
  have hFarLe : ∀ p, far p ≤ ‖(diff-near) p‖ := by
    intro p
    rw [hsplit]
    exact le_add_of_nonneg_left (hRefNonneg p)
  have hRefSum : Summable ref := Summable.of_nonneg_of_le hRefNonneg hRefLe hnorm
  have hFarSum : Summable far := Summable.of_nonneg_of_le hFarNonneg hFarLe hnorm
  have hR : (∑' p, ref p) ≤ 8 * (B + D * Real.log (|T|+2)) := by
    simpa [ref,w] using hRef T
  have hF : (∑' p, far p) ≤ 24 * (B' + D' * Real.log (|T|+2)) := by
    simpa [far,diff,w] using (hFar hs hlo hhi).2
  change ‖(∑' p, diff p) - (∑' p, near p)‖ ≤ _
  rw [← hd.tsum_sub hn]
  calc
    ‖∑' p, (diff-near) p‖ ≤ ∑' p, ‖(diff-near) p‖ := norm_tsum_le_tsum_norm hnorm
    _ = ∑' p, (ref p + far p) := tsum_congr hsplit
    _ = (∑' p, ref p) + (∑' p, far p) := hRefSum.tsum_add hFarSum
    _ ≤ _ := add_le_add hR hF

/-- The zeta logarithmic derivative on the horizontal strip differs from
its near-zero sum and explicit reference, pole and gamma terms by a
logarithmically bounded remainder. -/
theorem exists_zeta_logDeriv_near_zero_remainder_le_log :
    ∃ B D B' D' : ℝ, 0 < B ∧ 0 < D ∧ 0 < B' ∧ 0 < D' ∧
      ∀ {T : ℝ} {s : ℂ}, s.im = T → -(1:ℝ)/2 ≤ s.re → s.re ≤ 2 →
        s ≠ 0 → s ≠ 1 → riemannZeta s ≠ 0 →
      ‖logDeriv riemannZeta s -
        logDeriv riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I) +
        1/(s-1) - 1/(((2 : ℂ) + (T : ℂ) * Complex.I)-1) +
        (1/2 : ℂ)*Complex.digamma (s/2+1) -
        (1/2 : ℂ)*Complex.digamma (((2 : ℂ) + (T : ℂ) * Complex.I)/2+1) -
        (∑' p : RiemannXiDivisorZeroIndex,
          if |T - (riemannXiDivisorZeroValue p).im| < 1 then
            1 / (s - riemannXiDivisorZeroValue p) else 0)‖ ≤
      8 * (B + D * Real.log (|T| + 2)) +
        24 * (B' + D' * Real.log (|T| + 2)) := by
  obtain ⟨B,D,B',D',hB,hD,hB',hD',hrem⟩ := exists_xi_difference_remainder_le_log
  refine ⟨B,D,B',D',hB,hD,hB',hD',?_⟩
  intro T s hs hlo hhi hs0 hs1 hzs
  let w : ℂ := 2 + (T : ℂ) * Complex.I
  have hwre : w.re = 2 := by simp [w,Complex.mul_re]
  have hw0 : w ≠ 0 := by intro h; have hr := congrArg Complex.re h; rw [hwre] at hr; norm_num at hr
  have hw1 : w ≠ 1 := by intro h; have hr := congrArg Complex.re h; rw [hwre] at hr; norm_num at hr
  have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hwre]; norm_num)
  have hid := (zeta_logDeriv_two_point_xi_difference (s := s) (w := w)
    (by linarith) hs0 hs1 hzs (by rw [hwre]; norm_num) hw0 hw1 hzw).2
  have hb := hrem hs hlo hhi hs0 hs1 hzs
  have heq : logDeriv riemannZeta s - logDeriv riemannZeta w +
        1/(s-1) - 1/(w-1) +
        (1/2 : ℂ)*Complex.digamma (s/2+1) - (1/2 : ℂ)*Complex.digamma (w/2+1) -
        (∑' p : RiemannXiDivisorZeroIndex,
          if |T - (riemannXiDivisorZeroValue p).im| < 1 then
            1 / (s - riemannXiDivisorZeroValue p) else 0) =
      (∑' p : RiemannXiDivisorZeroIndex,
          (1/(s-riemannXiDivisorZeroValue p) - 1/(w-riemannXiDivisorZeroValue p))) -
        (∑' p : RiemannXiDivisorZeroIndex,
          if |T - (riemannXiDivisorZeroValue p).im| < 1 then
            1 / (s - riemannXiDivisorZeroValue p) else 0) := by
    linear_combination hid
  change ‖logDeriv riemannZeta s - logDeriv riemannZeta w +
        1/(s-1) - 1/(w-1) +
        (1/2 : ℂ)*Complex.digamma (s/2+1) - (1/2 : ℂ)*Complex.digamma (w/2+1) -
        (∑' p : RiemannXiDivisorZeroIndex,
          if |T - (riemannXiDivisorZeroValue p).im| < 1 then
            1 / (s - riemannXiDivisorZeroValue p) else 0)‖ ≤ _
  rw [heq]
  simpa [w] using hb

#print axioms exists_zeta_logDeriv_near_zero_remainder_le_log

#print axioms exists_xi_difference_remainder_le_log
end PrimeShifts
