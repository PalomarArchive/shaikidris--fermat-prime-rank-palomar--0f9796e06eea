module
public import FermatSpanOverlap
public import FermatStepLadderArithmetic
public import FermatStepQuadratic
public import Mathlib.Data.Nat.Log
@[expose] public section

/-!
# The finite sum of work on exceptional square-root-rank starts

Long spans are charged by dyadic length. The prime-deficit count and the
quadratic cost cancel their opposing length factors in each bin.
-/

namespace FermatRank

open Finset

/-- A positive starting length and the binary logarithm assign every longer
span to a dyadic bin with its lower endpoint open. -/
theorem dyadic_span_bin_bounds {H d : ℕ} (hH : 0 < H) (hd : H < d) :
    let Y := H * 2 ^ Nat.log 2 ((d - 1) / H)
    Y < d ∧ d ≤ 2 * Y := by
  let n := (d - 1) / H
  have hn : 0 < n := by
    have := (Nat.le_div_iff_mul_le hH).2 (show 1 * H ≤ d - 1 by omega)
    exact this
  have hl := (Nat.le_div_iff_mul_le hH).1 (Nat.pow_log_le_self 2 hn.ne')
  have hu := (Nat.div_lt_iff_lt_mul hH).1 (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n)
  change 2 ^ Nat.log 2 n * H ≤ d - 1 at hl
  rw [pow_succ] at hu
  have heq : 2 ^ Nat.log 2 n * 2 * H = 2 * (H * 2 ^ Nat.log 2 n) := by ring
  rw [heq] at hu
  change H * 2 ^ Nat.log 2 n < d ∧ d ≤ 2 * (H * 2 ^ Nat.log 2 n)
  exact ⟨by rw [mul_comm]; omega, by omega⟩

/-- The finite exceptional work is bounded by the short-bin contribution
and the number of long bins times their common bound. The only count
estimate is on actual prime-deficient integer starts. -/
theorem sum_exceptional_fermatSteps_le_of_deficitCounts {X C U : ℝ} (hX : 2 < X)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (K H : ℕ) (hH2 : 2 ≤ H) (hH : Real.sqrt X ≤ H)
    (hK : (K : ℝ) ≤ C * Real.sqrt X) (hbudget : (K : ℝ) ≤ (H : ℝ) / (128 * Real.log X))
    (rank : ℕ → ℕ) (bad : Finset ℕ) (hbad : bad ⊆ primeStartIndices X)
    (hrank : ∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K)
    (hspan : ∀ i ∈ primeStartIndices X, primeSpan i (rank i) ≤ X ^ (3 / 5 : ℝ))
    (hdef : ∀ Y : ℕ, H ≤ Y → (Y : ℝ) ≤ X ^ (3 / 5 : ℝ) →
      ((fermatDeficitStarts X Y).card : ℝ) ≤ U * Real.sqrt X / Y) :
    ∑ i ∈ bad, (fermatStepsAtRank i (rank i) : ℝ) ≤
      (bad.card : ℝ) * (1 + (H : ℝ) ^ 2 / (16 * X)) +
        ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) * (6 * C * U) := by
  have hx : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hXpow : X ^ (3 / 5 : ℝ) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (3 / 5 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one X)
  let T (i : ℕ) : ℝ := fermatStepsAtRank i (rank i)
  let d (i : ℕ) : ℕ := nthPrime (i + rank i) - nthPrime i
  let short := bad.filter (fun i => d i ≤ H)
  let long := bad.filter (fun i => ¬d i ≤ H)
  let f (i : ℕ) := Nat.log 2 ((d i - 1) / H)
  let bins := range (Nat.log 2 ⌊X⌋₊ + 1)
  have hd (i : ℕ) : (d i : ℝ) = primeSpan i (rank i) := by
    unfold d primeSpan
    exact Nat.cast_sub (show nthPrime i ≤ nthPrime (i + rank i) from
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right _ _))
  have Tupper (i : ℕ) (hi : i ∈ primeStartIndices X) : T i ≤ 1 + (d i : ℝ) ^ 2 / (16 * X) := by
    have hp := ((mem_primeStartIndices_iff hx.le i).1 hi).1
    have hp2 : 2 < nthPrime i := by exact_mod_cast (show 2 < (nthPrime i : ℝ) by linarith)
    have hk := (hrank i hi).1
    have hpq : nthPrime i < nthPrime (i + rank i) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have he := (fermatStepCount_quadratic_bounds (p := nthPrime i) (q := nthPrime (i + rank i))
      (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) hp2 hpq).2
    change T i ≤ 1 + primeSpan i (rank i) ^ 2 / (16 * (nthPrime i : ℝ)) at he
    rw [← hd] at he
    exact he.trans (add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg (d i : ℝ)) (by positivity)
      (mul_le_mul_of_nonneg_left hp.le (by norm_num))) 1)
  have hshort : ∑ i ∈ short, T i ≤ (bad.card : ℝ) * (1 + (H : ℝ) ^ 2 / (16 * X)) := calc
    _ ≤ ∑ _i ∈ short, (1 + (H : ℝ) ^ 2 / (16 * X)) := by
      apply sum_le_sum
      intro i hi
      exact (Tupper i (hbad (mem_filter.mp hi).1)).trans (add_le_add_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg (d i))
          (Nat.cast_le.mpr (mem_filter.mp hi).2) 2) (by positivity)) 1)
    _ = (short.card : ℝ) * (1 + (H : ℝ) ^ 2 / (16 * X)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)
  have hmap : ∀ i ∈ long, f i ∈ bins := by
    intro i hi
    have hds : (d i : ℝ) ≤ X := (hd i).trans_le ((hspan i (hbad (mem_filter.mp hi).1)).trans hXpow)
    have hdn : d i ≤ ⌊X⌋₊ := Nat.le_floor hds
    have hquot : (d i - 1) / H ≤ ⌊X⌋₊ := (Nat.div_le_self _ _).trans (Nat.sub_le _ _ |>.trans hdn)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hquot))
  have hbin (j : ℕ) : ∑ i ∈ long.filter (fun i => f i = j), T i ≤ 6 * C * U := by
    let s := long.filter (fun i => f i = j)
    let Y := H * 2 ^ j
    by_cases hempty : s = ∅
    · change (∑ i ∈ s, T i) ≤ _
      simpa only [hempty, sum_empty] using (show 0 ≤ 6 * C * U by positivity)
    have hHY : H ≤ Y := by
      dsimp [Y]
      exact Nat.le_mul_of_pos_right H (Nat.pow_pos (by norm_num))
    have hY2 : 2 ≤ Y := hH2.trans hHY
    have hY0 : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have hYsq : X ≤ (Y : ℝ) ^ 2 := by
      have hHp := hH.trans (show (H : ℝ) ≤ Y by exact_mod_cast hHY)
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg X) hHp 2
      rwa [Real.sq_sqrt hx.le] at hh
    have hb (i : ℕ) (hi : i ∈ s) : Y < d i ∧ d i ≤ 2 * Y := by
      obtain ⟨hil, hj⟩ := mem_filter.mp hi
      have hh := dyadic_span_bin_bounds (show 0 < H by omega) (not_le.mp (mem_filter.mp hil).2)
      change H * 2 ^ f i < d i ∧ d i ≤ 2 * (H * 2 ^ f i) at hh
      simpa only [hj] using hh
    have hsSub : s ⊆ (primeStartIndices X).filter fun i => (Y : ℝ) < primeSpan i (rank i) := by
      intro i hi
      refine mem_filter.mpr ⟨hbad (mem_filter.mp (mem_filter.mp hi).1).1, ?_⟩
      rw [← hd]
      exact_mod_cast (hb i hi).1
    have hYL : (Y : ℝ) ≤ X ^ (3 / 5 : ℝ) := by
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hempty
      exact (mem_filter.mp (hsSub hi)).2.le.trans (hspan i (mem_filter.mp (hsSub hi)).1)
    have hcover := card_longSpan_mul_half_le_deficitStarts (by linarith : 1 < X) Y K (hYL.trans hXpow)
      (hbudget.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hHY) (by positivity))) rank
      (fun i hi => (hrank i hi).2)
    have hcover' : s.card * (Y / 2) ≤ K * (fermatDeficitStarts X Y).card :=
      (Nat.mul_le_mul_right _ (card_le_card hsSub)).trans hcover
    have hcast : (s.card : ℝ) * ((Y / 2 : ℕ) : ℝ) ≤ (K : ℝ) * (fermatDeficitStarts X Y).card := by
      exact_mod_cast hcover'
    have hcut : (Y : ℝ) ≤ 3 * ((Y / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show Y ≤ 3 * (Y / 2) by omega)
    have hcard : (s.card : ℝ) * Y ≤ 3 * (C * Real.sqrt X) * (U * Real.sqrt X / Y) := calc
      _ ≤ (s.card : ℝ) * (3 * ((Y / 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hcut (by positivity)
      _ = 3 * ((s.card : ℝ) * ((Y / 2 : ℕ) : ℝ)) := by ring
      _ ≤ 3 * ((K : ℝ) * (fermatDeficitStarts X Y).card) := mul_le_mul_of_nonneg_left hcast (by norm_num)
      _ ≤ 3 * ((C * Real.sqrt X) * (U * Real.sqrt X / Y)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hK (hdef Y hHY hYL) (Nat.cast_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by ring
    have hcapT (i : ℕ) (hi : i ∈ s) : T i ≤ 2 * (Y : ℝ) ^ 2 / X := by
      have hu := (Tupper i (mem_filter.mp (hsSub hi)).1).trans (add_le_add_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg (d i))
          (show (d i : ℝ) ≤ 2 * Y by exact_mod_cast (hb i hi).2) 2) (by positivity)) 1)
      have hdiv : 1 ≤ (Y : ℝ) ^ 2 / X := (one_le_div hx).2 hYsq
      have heq : (2 * (Y : ℝ)) ^ 2 / (16 * X) = ((Y : ℝ) ^ 2 / X) / 4 := by ring
      rw [heq] at hu
      linarith only [hu, hdiv, show 2 * (Y : ℝ) ^ 2 / X = 2 * ((Y : ℝ) ^ 2 / X) by ring]
    change (∑ i ∈ s, T i) ≤ _
    calc
      _ ≤ ∑ _i ∈ s, 2 * (Y : ℝ) ^ 2 / X := sum_le_sum hcapT
      _ = ((s.card : ℝ) * Y) * (2 * (Y : ℝ) / X) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (3 * (C * Real.sqrt X) * (U * Real.sqrt X / Y)) * (2 * (Y : ℝ) / X) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 6 * C * U * (Real.sqrt X ^ 2 / X) := by field_simp [hx.ne', hY0.ne']; ring
      _ = _ := by rw [Real.sq_sqrt hx.le, div_self hx.ne', mul_one]
  have hlong : ∑ i ∈ long, T i ≤ ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) * (6 * C * U) := calc
    _ = ∑ j ∈ bins, ∑ i ∈ long.filter (fun i => f i = j), T i :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ _j ∈ bins, 6 * C * U := sum_le_sum (fun j _ => hbin j)
    _ = _ := by simp [bins, nsmul_eq_mul]
  rw [← sum_filter_add_sum_filter_not bad (fun i => d i ≤ H) T]
  exact add_le_add hshort hlong

end FermatRank
