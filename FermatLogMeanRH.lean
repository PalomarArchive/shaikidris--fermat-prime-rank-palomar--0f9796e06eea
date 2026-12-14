module
public import FermatLogSpansRH

@[expose] public section

/-! # Mean work for log ranks and for power exponent one half -/

namespace FermatRank
open Filter Finset Real
open scoped Classical Topology

/-- The full logarithmic continuum (1.7), including negative γ. -/
theorem eventually_fermatLogRankMean_sub_le_rh (h : RiemannHypothesis)
    (c γ : ℝ) (hc : 0 < c) (hγ : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |fermatRankMean X (fun i => fermatLogRank c γ (nthPrime i)) -
        c ^ 2 / 16 * log X ^ (2 - 2 * γ)| ≤ C * (log X ^ (1 - 2 * γ) + 1) := by
  apply eventually_fermatLogRankMean_sub_le c γ hc hγ
  refine ⟨5, by norm_num, ?_⟩
  filter_upwards [eventually_log_rank_spans_rh h c γ (1-γ) hc hγ (by linarith),
    eventually_gt_atTop (1:ℝ)] with X hbad hX
  have hx : 0 < X := by linarith
  have hl := log_pos hX
  obtain ⟨B,hB,hcard,he,hg⟩ := hbad
  refine ⟨⟨B,∅,hB,empty_subset _,disjoint_empty_right B,?_,?_,?_,?_,?_⟩⟩
  · exact hcard.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by norm_num)) (by positivity))
  · rw [card_empty,Nat.cast_zero]
    positivity
  · exact fun i hi => (he i hi).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  · simp
  · simpa only [union_empty] using hg

private theorem half_rank_eq_log_rank (c : ℝ) (p : ℕ) :
    fermatPowerRank c (1/2) p = fermatLogRank c 0 p := by
  simp [fermatPowerRank,fermatLogRank,Real.sqrt_eq_rpow]

/-- At β = 1/2 the typical precision must save three powers of log X.
Use b = 2 at γ = 0 in the absolute span estimate. -/
theorem eventually_normalizedFermatPowerRankMean_half_rh (h : RiemannHypothesis)
    (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |normalizedFermatPowerRankMean X c (1/2) - c ^ 2 / 16| ≤ C / log X := by
  have hs : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
      Nonempty (PowerRankSpanDecomposition X c (1/2) A) := by
    refine ⟨5,by norm_num,?_⟩
    filter_upwards [eventually_log_rank_spans_rh h c 0 2 hc (by norm_num) (by norm_num),
      eventually_gt_atTop (1:ℝ)] with X hbad hX
    have hx : 0 < X := by linarith
    have hl := log_pos hX
    obtain ⟨B,hB,hcard,he,hg⟩ := hbad
    refine ⟨⟨B,∅,hB,empty_subset _,disjoint_empty_right B,?_,?_,?_,?_,?_⟩⟩
    · exact hcard.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by norm_num)) (by positivity))
    · rw [card_empty,Nat.cast_zero]
      positivity
    · intro i hi
      unfold fermatPowerRankSpan
      rw [half_rank_eq_log_rank]
      exact (he i hi).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    · simp
    · rw [union_empty]
      intro i hi
      have hp := ((mem_primeStartIndices_iff hx.le i).mp (mem_sdiff.mp hi).1).1
      have hp0 := hx.trans hp
      have hlog := log_le_log hx hp.le
      have hlp := hl.trans_le hlog
      have hr := hg i hi
      rw [sub_zero,Real.rpow_one,Real.rpow_neg hlp.le,
        Real.rpow_two] at hr
      unfold fermatPowerRankSpan
      rw [half_rank_eq_log_rank,← Real.sqrt_eq_rpow]
      refine hr.trans ?_
      calc
        _ = 5 * (√(nthPrime i:ℝ) * log (nthPrime i)) / log (nthPrime i) ^ 3 := by field_simp
        _ ≤ _ := by gcongr
  have hm := eventually_normalizedFermatPowerRankMean_sub_le c (1/2) hc le_rfl (by norm_num) hs
  norm_num at hm ⊢
  exact hm

end FermatRank
