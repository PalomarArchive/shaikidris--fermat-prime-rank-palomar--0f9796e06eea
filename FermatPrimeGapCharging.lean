module
public import FermatFiniteTail
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section

/-!
# Charging variable-rank prime spans to elementary gaps

The start's rank may vary over the block. Each gap is charged by at most the
common rank bound, including when the span crosses the dyadic endpoint.
-/

namespace FermatRank

open Finset

/-- The length of the elementary gap starting at prime index `j`. -/
noncomputable def primeGap (j : ℕ) : ℝ :=
  (nthPrime (j + 1) : ℝ) - (nthPrime j : ℝ)

/-- The length from prime index `i` to its `k`th successor. -/
noncomputable def primeSpan (i k : ℕ) : ℝ :=
  (nthPrime (i + k) : ℝ) - (nthPrime i : ℝ)

/-- The sum of the lengths at least `threshold` among the prescribed gaps. -/
noncomputable def primeGapLengthSum (indices : Finset ℕ) (threshold : ℝ) : ℝ :=
  ∑ j ∈ indices.filter (fun j => threshold ≤ primeGap j), primeGap j

/-- Prime spans have nonnegative length. -/
theorem primeSpan_nonneg (i k : ℕ) : 0 ≤ primeSpan i k := by
  have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  exact sub_nonneg.mpr (by exact_mod_cast hmono (Nat.le_add_right i k))

/-- Elementary gaps have nonnegative length. -/
theorem primeGap_nonneg (j : ℕ) : 0 ≤ primeGap j :=
  primeSpan_nonneg j 1

/-- The gaps in a prime span telescope to its length. -/
theorem sum_Ico_primeGap (i k : ℕ) :
    ∑ j ∈ Ico i (i + k), primeGap j = primeSpan i k :=
  sum_Ico_sub (fun j : ℕ => (nthPrime j : ℝ)) (Nat.le_add_right i k)

/-- At most `K` starts can use a fixed elementary gap under a variable rank rule. -/
theorem card_starts_using_gap_le (starts : Finset ℕ) (rank : ℕ → ℕ) (K j : ℕ)
    (hrank : ∀ i ∈ starts, rank i ≤ K) :
    (starts.filter (fun i => j ∈ Ico i (i + rank i))).card ≤ K := by
  have hsub : starts.filter (fun i => j ∈ Ico i (i + rank i)) ⊆
      Ico (j + 1 - K) (j + 1) := by
    intro i hi
    obtain ⟨histart, hgap⟩ := mem_filter.mp hi
    obtain ⟨hleft, hright⟩ := mem_Ico.mp hgap
    have := hrank i histart
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  calc
    _ ≤ (Ico (j + 1 - K) (j + 1)).card := card_le_card hsub
    _ ≤ K := by simp only [Nat.card_Ico]; omega

/-- Summing the retained gaps over all spans costs at most the common rank bound. -/
theorem sum_spanGapLength_le (starts gaps : Finset ℕ) (rank : ℕ → ℕ) (K : ℕ)
    (threshold : ℝ) (hrank : ∀ i ∈ starts, rank i ≤ K)
    (hsubset : ∀ i ∈ starts, Ico i (i + rank i) ⊆ gaps) :
    ∑ i ∈ starts, primeGapLengthSum (Ico i (i + rank i)) threshold ≤
      (K : ℝ) * primeGapLengthSum gaps threshold := by
  let retained := gaps.filter (fun j => threshold ≤ primeGap j)
  have hsum (i : ℕ) (hi : i ∈ starts) :
      primeGapLengthSum (Ico i (i + rank i)) threshold =
        ∑ j ∈ retained, if j ∈ Ico i (i + rank i) then primeGap j else 0 := by
    rw [← sum_filter]
    unfold primeGapLengthSum
    congr 1
    ext j
    simp only [retained, mem_filter]
    exact ⟨fun ⟨hj, hg⟩ => ⟨⟨hsubset i hi hj, hg⟩, hj⟩, fun ⟨⟨_, hg⟩, hj⟩ => ⟨hj, hg⟩⟩
  calc
    _ = ∑ i ∈ starts, ∑ j ∈ retained,
        if j ∈ Ico i (i + rank i) then primeGap j else 0 := sum_congr rfl hsum
    _ = ∑ j ∈ retained, ∑ i ∈ starts,
        if j ∈ Ico i (i + rank i) then primeGap j else 0 := sum_comm
    _ ≤ ∑ j ∈ retained, (K : ℝ) * primeGap j := by
      apply sum_le_sum
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_starts_using_gap_le starts rank K j hrank)
        (primeGap_nonneg j)
    _ = _ := (mul_sum _ _ _).symm

/-- If the span is at least twice the maximum total discarded length,
the retained gaps account for at least half of it. -/
theorem primeSpan_le_twice_retainedGapLength (i k : ℕ) (threshold : ℝ)
    (hthreshold : 0 ≤ threshold) (hspan : 2 * (k : ℝ) * threshold ≤ primeSpan i k) :
    primeSpan i k ≤ 2 * primeGapLengthSum (Ico i (i + k)) threshold := by
  let discarded := (Ico i (i + k)).filter (fun j => ¬threshold ≤ primeGap j)
  have hsum : primeGapLengthSum (Ico i (i + k)) threshold +
      ∑ j ∈ discarded, primeGap j = primeSpan i k := by
    rw [primeGapLengthSum, show discarded = _ from rfl,
      sum_filter_add_sum_filter_not, sum_Ico_primeGap]
  have hdiscard : ∑ j ∈ discarded, primeGap j ≤ (k : ℝ) * threshold := by
    calc
      _ ≤ ∑ _j ∈ discarded, threshold := sum_le_sum (fun j hj => (not_le.mp (mem_filter.mp hj).2).le)
      _ = (discarded.card : ℝ) * threshold := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        exact_mod_cast (card_filter_le (Ico i (i + k)) _).trans_eq (by simp)) hthreshold
  linarith

/-- The total length of the charged spans is bounded by twice the common
rank bound times the total length of the qualifying elementary gaps. -/
theorem sum_primeSpan_le_gapLength (starts gaps : Finset ℕ) (rank : ℕ → ℕ) (K : ℕ)
    (threshold : ℝ) (hthreshold : 0 ≤ threshold) (hrank : ∀ i ∈ starts, rank i ≤ K)
    (hsubset : ∀ i ∈ starts, Ico i (i + rank i) ⊆ gaps)
    (hspan : ∀ i ∈ starts, 2 * (rank i : ℝ) * threshold ≤ primeSpan i (rank i)) :
    ∑ i ∈ starts, primeSpan i (rank i) ≤ 2 * K * primeGapLengthSum gaps threshold := by
  calc
    _ ≤ ∑ i ∈ starts, 2 * primeGapLengthSum (Ico i (i + rank i)) threshold :=
      sum_le_sum (fun i hi => primeSpan_le_twice_retainedGapLength _ _ _ hthreshold (hspan i hi))
    _ = 2 * ∑ i ∈ starts, primeGapLengthSum (Ico i (i + rank i)) threshold := (mul_sum ..).symm
    _ ≤ 2 * ((K : ℝ) * primeGapLengthSum gaps threshold) :=
      mul_le_mul_of_nonneg_left (sum_spanGapLength_le starts gaps rank K threshold hrank hsubset)
        (by norm_num)
    _ = _ := by ring

/-- A prime span whose endpoints lie in `(X, 4X]` uses elementary gaps
starting in one of the two dyadic blocks based at `X` and `2X`. -/
theorem span_gaps_subset_two_blocks {X : ℝ} (hX : 0 ≤ X) (i k : ℕ)
    (hleft : X < (nthPrime i : ℝ)) (hright : (nthPrime (i + k) : ℝ) ≤ 4 * X) :
    Ico i (i + k) ⊆ primeStartIndices X ∪ primeStartIndices (2 * X) := by
  intro j hj
  obtain ⟨hij, hjk⟩ := mem_Ico.mp hj
  have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  have hjleft : X < (nthPrime j : ℝ) := hleft.trans_le (by exact_mod_cast hmono hij)
  have hjright : (nthPrime j : ℝ) ≤ 4 * X :=
    (show (nthPrime j : ℝ) ≤ nthPrime (i + k) by exact_mod_cast hmono hjk.le).trans hright
  by_cases hjfirst : (nthPrime j : ℝ) ≤ 2 * X
  · exact mem_union_left _ ((mem_primeStartIndices_iff hX j).2 ⟨hjleft, hjfirst⟩)
  · exact mem_union_right _ ((mem_primeStartIndices_iff (by positivity) j).2
      ⟨lt_of_not_ge hjfirst, by linarith⟩)

end FermatRank
