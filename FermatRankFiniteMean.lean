module
public import FermatStepLadderArithmetic
@[expose] public section

/-!
# Finite means of exact Fermat step counts over the actual starts
-/

namespace FermatRank

open Finset


/-- An absolute deviation sum bounds the deviation of the actual mean. -/
theorem abs_fermatRankMean_sub_le_of_sum {X z B : ℝ} (rank : ℕ → ℕ)
    (hpos : 0 < ((primeStartIndices X).card : ℝ))
    (hsum : ∑ i ∈ primeStartIndices X, |(fermatStepsAtRank i (rank i) : ℝ) - z| ≤
      B * (primeStartIndices X).card) : |fermatRankMean X rank - z| ≤ B := by
  let N : ℝ := (primeStartIndices X).card
  unfold fermatRankMean
  change |(∑ i ∈ primeStartIndices X, (fermatStepsAtRank i (rank i) : ℝ)) / N - z| ≤ B
  rw [show (∑ i ∈ primeStartIndices X, (fermatStepsAtRank i (rank i) : ℝ)) / N - z =
    (∑ i ∈ primeStartIndices X, ((fermatStepsAtRank i (rank i) : ℝ) - z)) / N by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      change _ = (_ - N * z) / N
      have hN : N ≠ 0 := hpos.ne'
      field_simp [hN],
    abs_div, abs_of_pos hpos]
  exact (div_le_iff₀ hpos).2 ((abs_sum_le_sum_abs _ _).trans hsum)

/-- Bounds on the exceptional count and its total work transfer a pointwise
interval on the good starts to an interval for the actual mean. -/
theorem fermatRankMean_between_of_exceptional_work {X lo hi B : ℝ} (rank : ℕ → ℕ)
    (bad : Finset ℕ) (hbad : bad ⊆ primeStartIndices X)
    (hpos : 0 < ((primeStartIndices X).card : ℝ)) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hbadCard : (bad.card : ℝ) ≤ B * (primeStartIndices X).card)
    (hbadWork : ∑ i ∈ bad, (fermatStepsAtRank i (rank i) : ℝ) ≤ B * (primeStartIndices X).card)
    (hgood : ∀ i ∈ primeStartIndices X \ bad,
      lo ≤ (fermatStepsAtRank i (rank i) : ℝ) ∧ (fermatStepsAtRank i (rank i) : ℝ) ≤ hi) :
    lo - lo * B ≤ fermatRankMean X rank ∧ fermatRankMean X rank ≤ hi + B := by
  let N : ℝ := (primeStartIndices X).card
  let G := primeStartIndices X \ bad
  let T (i : ℕ) : ℝ := fermatStepsAtRank i (rank i)
  have hG : (G.card : ℝ) = N - (bad.card : ℝ) := by
    dsimp [G, N]
    rw [card_sdiff_of_subset hbad, Nat.cast_sub (card_le_card hbad)]
  have hpart : (∑ i ∈ G, T i) + ∑ i ∈ bad, T i = ∑ i ∈ primeStartIndices X, T i := sum_sdiff hbad
  have hlow : (lo - lo * B) * N ≤ ∑ i ∈ primeStartIndices X, T i := calc
    _ ≤ lo * (G.card : ℝ) := by
      rw [hG]
      nlinarith only [mul_le_mul_of_nonneg_left hbadCard hlo]
    _ = ∑ _i ∈ G, lo := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (∑ i ∈ G, T i) + ∑ i ∈ bad, T i := by
      have hleft : (∑ _i ∈ G, lo) ≤ ∑ i ∈ G, T i := sum_le_sum fun i hiG => (hgood i hiG).1
      have hright : 0 ≤ ∑ i ∈ bad, T i := by positivity
      simpa only [add_zero] using add_le_add hleft hright
    _ = _ := hpart
  have hupp : (∑ i ∈ primeStartIndices X, T i) ≤ (hi + B) * N := calc
    _ = (∑ i ∈ G, T i) + ∑ i ∈ bad, T i := hpart.symm
    _ ≤ (∑ _i ∈ G, hi) + B * N := add_le_add
      (sum_le_sum fun i hiG => (hgood i hiG).2) hbadWork
    _ ≤ N * hi + B * N := by
      rw [sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hhi) le_rfl
    _ = _ := by ring
  exact ⟨(le_div_iff₀ hpos).2 hlow, (div_le_iff₀ hpos).2 hupp⟩

/-- Comparing positive ranks pointwise compares their actual mean steps. -/
theorem fermatRankMean_mono {X : ℝ} (hX : 2 ≤ X) (rank r : ℕ → ℕ)
    (hcap : ∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ r i) :
    fermatRankMean X rank ≤ fermatRankMean X r := by
  unfold fermatRankMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i hi
  have hp := ((mem_primeStartIndices_iff (by linarith : 0 ≤ X) i).1 hi).1
  have hp2 : 2 < nthPrime i := by exact_mod_cast (hX.trans_lt hp)
  exact_mod_cast fermatStepsAtRank_mono hp2 (hcap i hi).1 (hcap i hi).2

/-- A nonempty block of distinct-prime starts has mean step count at least one. -/
theorem one_le_fermatRankMean {X : ℝ} (hX : 2 ≤ X) (rank : ℕ → ℕ)
    (hpos : 0 < ((primeStartIndices X).card : ℝ))
    (hrank : ∀ i ∈ primeStartIndices X, 1 ≤ rank i) : 1 ≤ fermatRankMean X rank := by
  unfold fermatRankMean
  apply (le_div_iff₀ hpos).2
  rw [one_mul]
  calc
    _ = ∑ _i ∈ primeStartIndices X, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hp := ((mem_primeStartIndices_iff (by linarith : 0 ≤ X) i).1 hi).1
      have hp2 : 2 < nthPrime i := by exact_mod_cast (hX.trans_lt hp)
      exact_mod_cast one_le_fermatStepsAtRank hp2 (hrank i hi)

end FermatRank
