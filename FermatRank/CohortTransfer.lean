module
public import FermatRank.Definitions
public import Mathlib.Tactic
@[expose] public section

/-!
# Finite `2K` Ordinal Cohort-Comparison Lemma (P3-T4)

Compares the reference prime-index interval `{i : a ≤ p_i < b}` against the exact product
cohort `{i : a² ≤ p_i p_{i + k(i)} < b²}` for any rank rule `k(i) ≤ K`, showing the
symmetric difference has cardinality at most `2 K` without invoking any prime-gap estimate.
-/

namespace FermatRank

/-- For any real cut `t > 0` and rank cap `K`, at most `K` prime indices `i` satisfy
`(nthPrime i : ℝ) < t ≤ (nthPrime (i + k i) : ℝ)` with `k i ≤ K`. -/
theorem card_crossing_cut_le (S : Finset ℕ) (k : ℕ → ℕ) (K : ℕ) (t : ℝ)
    (hk : ∀ i ∈ S, k i ≤ K) :
    (S.filter fun i => (nthPrime i : ℝ) < t ∧ t ≤ (nthPrime (i + k i) : ℝ)).card ≤ K := by
  have hinf := Nat.infinite_setOfPred_prime
  have hiff : ∀ m N : ℕ, Nat.nth Nat.Prime m < N ↔ m < Nat.count Nat.Prime N := by
    intro m N
    constructor
    · intro hlt
      have hsucc : Nat.count Nat.Prime (Nat.nth Nat.Prime m + 1) ≤ Nat.count Nat.Prime N :=
        Nat.count_monotone Nat.Prime hlt
      rw [Nat.count_succ, Nat.count_nth_of_infinite hinf m] at hsucc
      simp only [Nat.nth_mem_of_infinite hinf m, ↓reduceIte] at hsucc
      omega
    · intro hlt
      by_contra hge
      push Not at hge
      have hle : Nat.count Nat.Prime N ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime m) :=
        Nat.count_monotone Nat.Prime hge
      rw [Nat.count_nth_of_infinite hinf m] at hle
      omega
  set m := Nat.count Nat.Prime ⌈t⌉₊
  have hsub : (S.filter fun i => (nthPrime i : ℝ) < t ∧ t ≤ (nthPrime (i + k i) : ℝ)) ⊆
      Finset.Ico (m - K) m := by
    intro i hi
    simp only [Finset.mem_filter] at hi
    rcases hi with ⟨hiS, hlt, hge⟩
    have hki : k i ≤ K := hk i hiS
    have hlt_ceil : nthPrime i < ⌈t⌉₊ := Nat.lt_ceil.mpr hlt
    have hge_ceil : ⌈t⌉₊ ≤ nthPrime (i + k i) := Nat.ceil_le.mpr hge
    have hi_lt_m : i < m := (hiff i ⌈t⌉₊).mp hlt_ceil
    have hm_le : m ≤ i + k i := by
      by_contra h
      push Not at h
      have := (hiff (i + k i) ⌈t⌉₊).mpr h
      exact absurd hge_ceil (not_le_of_gt this)
    rw [Finset.mem_Ico]
    omega
  calc
    (S.filter fun i => (nthPrime i : ℝ) < t ∧ t ≤ (nthPrime (i + k i) : ℝ)).card
      ≤ (Finset.Ico (m - K) m).card := Finset.card_le_card hsub
    _ = m - (m - K) := Nat.card_Ico _ _
    _ ≤ K := by omega

/-- **Finite `2K` ordinal cohort-transfer lemma:** For `0 < a ≤ b` and `k i ≤ K` on `S`,
the symmetric difference between `{i ∈ S : a ≤ p_i < b}` and
`{i ∈ S : a² ≤ p_i * p_{i + k i} < b²}` has cardinality at most `2 * K`. -/
theorem cohort_symmDiff_card_le (S : Finset ℕ) (k : ℕ → ℕ) (K : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hk : ∀ i ∈ S, k i ≤ K) :
    let A := S.filter fun i => a ≤ (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) < b
    let B := S.filter fun i =>
      a ^ 2 ≤ (nthPrime i : ℝ) * (nthPrime (i + k i) : ℝ) ∧
      (nthPrime i : ℝ) * (nthPrime (i + k i) : ℝ) < b ^ 2
    (A \ B).card + (B \ A).card ≤ 2 * K := by
  intro A B
  have hmono : ∀ i, (nthPrime i : ℝ) ≤ (nthPrime (i + k i) : ℝ) := by
    intro i
    exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right i (k i))
  have h1 : A \ B ⊆ S.filter fun i => (nthPrime i : ℝ) < b ∧ b ≤ (nthPrime (i + k i) : ℝ) := by
    intro i hi
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter] at hi ⊢
    rcases hi with ⟨⟨hiS, ha_le, hlt_b⟩, hnotB⟩
    have hle_pq : (nthPrime i : ℝ) ≤ (nthPrime (i + k i) : ℝ) := hmono i
    have hge_a2 : a ^ 2 ≤ (nthPrime i : ℝ) * (nthPrime (i + k i) : ℝ) := by nlinarith
    have hge_b2 : b ^ 2 ≤ (nthPrime i : ℝ) * (nthPrime (i + k i) : ℝ) := by
      by_contra hlt_b2
      push Not at hlt_b2
      exact hnotB ⟨hiS, hge_a2, hlt_b2⟩
    refine ⟨hiS, hlt_b, ?_⟩
    by_contra hlt_qb
    push Not at hlt_qb
    have hnn : 0 ≤ (nthPrime i : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h2 : B \ A ⊆ S.filter fun i => (nthPrime i : ℝ) < a ∧ a ≤ (nthPrime (i + k i) : ℝ) := by
    intro i hi
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter] at hi ⊢
    rcases hi with ⟨⟨hiS, hge_a2, hlt_b2⟩, hnotA⟩
    have hle_pq : (nthPrime i : ℝ) ≤ (nthPrime (i + k i) : ℝ) := hmono i
    have hlt_b : (nthPrime i : ℝ) < b := by
      by_contra hge_b
      push Not at hge_b
      nlinarith
    have hlt_a : (nthPrime i : ℝ) < a := by
      by_contra hge_a
      push Not at hge_a
      exact hnotA ⟨hiS, hge_a, hlt_b⟩
    refine ⟨hiS, hlt_a, ?_⟩
    by_contra hlt_qa
    push Not at hlt_qa
    have hnn : 0 ≤ (nthPrime i : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hc1 := le_trans (Finset.card_le_card h1) (card_crossing_cut_le S k K b hk)
  have hc2 := le_trans (Finset.card_le_card h2) (card_crossing_cut_le S k K a hk)
  omega

end FermatRank
