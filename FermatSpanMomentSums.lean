module
public import FermatLongSpanWork
public import FermatSmallRankMoment
@[expose] public section

/-!
# Finite sums of step excess over short and long spans

The long-window count and the quadratic cost cancel their length factors at
the moment endpoint. This keeps the rank factor linear.
-/

namespace FermatRank

open Finset

private theorem sum_le_of_dyadic_bins {H B J : ℕ} (hH : 0 < H)
    (s : Finset ℕ) (d : ℕ → ℕ) (w : ℕ → ℝ) (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hbound : ∀ i ∈ s, d i ≤ B) (hscale : ∀ i ∈ s, d i ≤ H * J) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hshort : ∀ i ∈ s, d i ≤ H → w i ≤ A)
    (hbin : ∀ Y : ℕ, H ≤ Y → Y ≤ B →
      ∑ i ∈ s.filter (fun i => Y < d i ∧ d i ≤ 2 * Y), w i ≤ D) :
    ∑ i ∈ s, w i ≤ (s.card : ℝ) * A + ((Nat.log 2 J + 1 : ℕ) : ℝ) * D := by
  let short := s.filter (fun i => d i ≤ H)
  let long := s.filter (fun i => ¬d i ≤ H)
  let f (i : ℕ) := Nat.log 2 ((d i - 1) / H)
  let bins := range (Nat.log 2 J + 1)
  have hs : ∑ i ∈ short, w i ≤ (s.card : ℝ) * A := calc
    _ ≤ ∑ _i ∈ short, A := sum_le_sum (fun i hi => hshort i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    _ = (short.card : ℝ) * A := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hA
  have hmaps : ∀ i ∈ long, f i ∈ bins := by
    intro i hi
    have hh : (d i - 1) / H ≤ J := Nat.div_le_of_le_mul
      ((Nat.sub_le _ _).trans (hscale i (mem_filter.mp hi).1))
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hh))
  have hb (j : ℕ) : ∑ i ∈ long.filter (fun i => f i = j), w i ≤ D := by
    let Y := H * 2 ^ j
    let t := long.filter (fun i => f i = j)
    by_cases ht : t = ∅
    · change (∑ i ∈ t, w i) ≤ _
      simpa only [ht, sum_empty] using hD
    have hHY : H ≤ Y := Nat.le_mul_of_pos_right H (Nat.pow_pos (by norm_num))
    have hsub : t ⊆ s.filter (fun i => Y < d i ∧ d i ≤ 2 * Y) := by
      intro i hi
      obtain ⟨hil, hj⟩ := mem_filter.mp hi
      have hy := dyadic_span_bin_bounds hH (not_le.mp (mem_filter.mp hil).2)
      change H * 2 ^ f i < d i ∧ d i ≤ 2 * (H * 2 ^ f i) at hy
      exact mem_filter.mpr ⟨(mem_filter.mp hil).1, by simpa only [hj] using hy⟩
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr ht
    have hY : Y ≤ B := (mem_filter.mp (hsub hi)).2.1.le.trans (hbound i (mem_filter.mp (hsub hi)).1)
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hw n (mem_filter.mp hn).1)).trans
      (hbin Y hHY hY)
  have hl : ∑ i ∈ long, w i ≤ ((Nat.log 2 J + 1 : ℕ) : ℝ) * D := calc
    _ = ∑ j ∈ bins, ∑ i ∈ long.filter (fun i => f i = j), w i :=
      (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _j ∈ bins, D := sum_le_sum (fun j _ => hb j)
    _ = _ := by simp [bins, nsmul_eq_mul]
  rw [← sum_filter_add_sum_filter_not s (fun i => d i ≤ H) w]
  exact add_le_add hs hl

/-- On any subset of the actual starts, the finite excess moment is bounded
by the short-span work on that subset and the uniform dyadic-bin bounds.
The deficit decay exponent is exactly `2r-1`. -/
theorem sum_fermatRankExcess_rpow_on_le_of_relative_bins {X U r : ℝ} (hX : 2 < X)
    (hU : 0 ≤ U) (hr : 1 ≤ r) (K H : ℕ) (hH2 : 2 ≤ H)
    (hbudget : (K : ℝ) ≤ (H : ℝ) / (128 * Real.log X)) (rank : ℕ → ℕ)
    (hrank : ∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K)
    (hspan : ∀ i ∈ primeStartIndices X, primeSpan i (rank i) ≤ X ^ (3 / 5 : ℝ))
    (hdef : ∀ Y : ℕ, H ≤ Y → (Y : ℝ) ≤ X ^ (3 / 5 : ℝ) →
      ((fermatDeficitStarts X Y).card : ℝ) ≤ U * (Real.sqrt X / Y) ^ (2 * r - 1))
    (J : ℕ) (hscale : ∀ i ∈ primeStartIndices X, primeSpan i (rank i) ≤ (H:ℝ)*J)
    (starts : Finset ℕ) (hstarts : starts ⊆ primeStartIndices X) :
    ∑ i ∈ starts, (fermatRankExcess i (rank i) : ℝ) ^ r ≤
      ((starts.filter fun i => 1 < fermatStepsAtRank i (rank i)).card : ℝ) *
        ((H : ℝ) / Real.sqrt X) ^ (2 * r) +
      ((Nat.log 2 J + 1 : ℕ) : ℝ) * (3 * K * U / Real.sqrt X) := by
  have hx : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  let P := Real.sqrt X
  have hP : 0 < P := Real.sqrt_pos.mpr hx
  have hPsq : P ^ 2 = X := Real.sq_sqrt hx.le
  let d (i : ℕ) := nthPrime (i + rank i) - nthPrime i
  let w (i : ℕ) := (fermatRankExcess i (rank i) : ℝ) ^ r
  let S := starts.filter fun i => 1 < fermatStepsAtRank i (rank i)
  have hd (i : ℕ) : (d i : ℝ) = primeSpan i (rank i) := by
    unfold d primeSpan
    exact Nat.cast_sub (show nthPrime i ≤ nthPrime (i + rank i) from
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right _ _))
  have hrestrict : ∑ i ∈ S, w i = ∑ i ∈ starts, w i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hnot
    have hnot' : ¬1 < fermatStepsAtRank i (rank i) := fun h => hnot (mem_filter.mpr ⟨hi, h⟩)
    have hE : fermatRankExcess i (rank i) = 0 := by
      unfold fermatRankExcess at *
      unfold fermatStepsAtRank at hnot'
      omega
    simp [w, hE, Real.zero_rpow (by linarith : r ≠ 0)]
  have hpoint (i : ℕ) (hi : i ∈ primeStartIndices X) {Y : ℕ} (hiY : d i ≤ 2 * Y) :
      w i ≤ ((Y : ℝ) / P) ^ (2 * r) := by
    have hp := ((mem_primeStartIndices_iff hx.le i).1 hi).1
    have he := fermatRankExcess_le_span_sq hX hp (hrank i hi).1
    rw [← hd] at he
    have he' : (fermatRankExcess i (rank i) : ℝ) ≤ ((Y : ℝ) / P) ^ 2 := calc
      _ ≤ (d i : ℝ) ^ 2 / (16 * X) := he
      _ ≤ (2 * (Y : ℝ)) ^ 2 / (16 * X) := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hiY) 2) (by positivity)
      _ ≤ _ := by
        rw [div_pow, hPsq]
        have hdiv : (2 * (Y : ℝ)) ^ 2 / (16 * X) = (Y : ℝ) ^ 2 / X / 4 := by ring
        rw [hdiv]
        linarith only [show 0 ≤ (Y : ℝ) ^ 2 / X by positivity]
    dsimp only [w]
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) he' (by linarith)).trans_eq (by
      rw [← Real.rpow_two ((Y : ℝ) / P), ← Real.rpow_mul (by positivity)] )
  have hshort (i : ℕ) (hi : i ∈ S) (hiH : d i ≤ H) : w i ≤ ((H : ℝ) / P) ^ (2 * r) :=
    hpoint i (hstarts (mem_filter.mp hi).1) (by omega)
  have hBin (Y : ℕ) (hHY : H ≤ Y) (hYcap : Y ≤ ⌊X ^ (3 / 5 : ℝ)⌋₊) :
      ∑ i ∈ S.filter (fun i => Y < d i ∧ d i ≤ 2 * Y), w i ≤ 3 * (K : ℝ) * U / P := by
    let s := S.filter (fun i => Y < d i ∧ d i ≤ 2 * Y)
    have hY2 := hH2.trans hHY
    have hY0 : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have hYL : (Y : ℝ) ≤ X ^ (3 / 5 : ℝ) := (Nat.cast_le.mpr hYcap).trans (Nat.floor_le (by positivity))
    have hYle : (Y : ℝ) ≤ X := hYL.trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (3 / 5 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one X))
    have hcover := card_longSpan_mul_half_le_deficitStarts (by linarith : 1 < X) Y K hYle
      (hbudget.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hHY) (by positivity))) rank
      (fun i hi => (hrank i hi).2)
    have hsub : s ⊆ (primeStartIndices X).filter fun i => (Y : ℝ) < primeSpan i (rank i) := by
      intro i hi
      refine mem_filter.mpr ⟨hstarts (mem_filter.mp (mem_filter.mp hi).1).1, ?_⟩
      rw [← hd]
      exact_mod_cast (mem_filter.mp hi).2.1
    have hcover' : s.card * (Y / 2) ≤ K * (fermatDeficitStarts X Y).card :=
      (Nat.mul_le_mul_right _ (card_le_card hsub)).trans hcover
    have hcast : (s.card : ℝ) * ((Y / 2 : ℕ) : ℝ) ≤ (K : ℝ) * (fermatDeficitStarts X Y).card := by exact_mod_cast hcover'
    have hcut : (Y : ℝ) ≤ 3 * ((Y / 2 : ℕ) : ℝ) := by exact_mod_cast (show Y ≤ 3 * (Y / 2) by omega)
    have hcard : (s.card : ℝ) ≤ (3 * (K : ℝ) * U / P) * (P / Y) ^ (2 * r) := by
      calc
        _ = (s.card : ℝ) * (Y : ℝ) / (Y : ℝ) := (mul_div_cancel_right₀ _ hY0.ne').symm
        _ ≤
            (3 * (K : ℝ) * U * (P / Y) ^ (2 * r - 1)) / Y := by
          apply div_le_div_of_nonneg_right _ hY0.le
          calc
            _ ≤ (s.card : ℝ) * (3 * ((Y / 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hcut (by positivity)
            _ = 3 * ((s.card : ℝ) * ((Y / 2 : ℕ) : ℝ)) := by ring
            _ ≤ 3 * ((K : ℝ) * (fermatDeficitStarts X Y).card) := mul_le_mul_of_nonneg_left hcast (by norm_num)
            _ ≤ 3 * ((K : ℝ) * (U * (P / Y) ^ (2 * r - 1))) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hdef Y hHY hYL) (by positivity)) (by norm_num)
            _ = _ := by ring
        _ = (3 * (K : ℝ) * U / P) * (P / Y) ^ (2 * r) := by
          have hpows : (P / (Y : ℝ)) ^ (2 * r) = (P / Y) ^ (2 * r - 1) * (P / Y) := calc
            _ = (P / (Y : ℝ)) ^ ((2 * r - 1) + 1) := congrArg (fun t : ℝ => (P / (Y : ℝ)) ^ t) (by ring)
            _ = _ := by rw [Real.rpow_add (div_pos hP hY0), Real.rpow_one]
          rw [hpows]
          field_simp
    have hcancel : (P / (Y : ℝ)) ^ (2 * r) * ((Y : ℝ) / P) ^ (2 * r) = 1 := by
      rw [← Real.mul_rpow (div_nonneg hP.le hY0.le) (div_nonneg hY0.le hP.le),
        show P / (Y : ℝ) * ((Y : ℝ) / P) = 1 by field_simp, Real.one_rpow]
    calc
      _ ≤ ∑ _i ∈ s, ((Y : ℝ) / P) ^ (2 * r) := sum_le_sum (fun i hi =>
        hpoint i (hstarts (mem_filter.mp (mem_filter.mp hi).1).1) (mem_filter.mp hi).2.2)
      _ = (s.card : ℝ) * ((Y : ℝ) / P) ^ (2 * r) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((3 * (K : ℝ) * U / P) * (P / Y) ^ (2 * r)) * ((Y : ℝ) / P) ^ (2 * r) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [mul_assoc, hcancel, mul_one]
  rw [← hrestrict]
  refine sum_le_of_dyadic_bins (J := J) (show 0 < H by omega) S d w _ _ (by positivity) (by positivity)
    (fun i hi => Nat.le_floor ((hd i).trans_le (hspan i (hstarts (mem_filter.mp hi).1))))
    ?_ (fun i _ => by dsimp [w]; positivity) hshort hBin
  intro i hi
  exact_mod_cast (hd i).trans_le (hscale i (hstarts (mem_filter.mp hi).1))

/-- Absolute endpoint version for arbitrary rank scales. -/
theorem sum_fermatRankExcess_rpow_on_le_of_deficitMoments {X U r : ℝ} (hX : 2 < X)
    (hU : 0 ≤ U) (hr : 1 ≤ r) (K H : ℕ) (hH2 : 2 ≤ H)
    (hbudget : (K : ℝ) ≤ (H : ℝ) / (128 * Real.log X)) (rank : ℕ → ℕ)
    (hrank : ∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K)
    (hspan : ∀ i ∈ primeStartIndices X, primeSpan i (rank i) ≤ X ^ (3 / 5 : ℝ))
    (hdef : ∀ Y : ℕ, H ≤ Y → (Y : ℝ) ≤ X ^ (3 / 5 : ℝ) →
      ((fermatDeficitStarts X Y).card : ℝ) ≤ U * (Real.sqrt X / Y) ^ (2 * r - 1))
    (starts : Finset ℕ) (hstarts : starts ⊆ primeStartIndices X) :
    ∑ i ∈ starts, (fermatRankExcess i (rank i) : ℝ) ^ r ≤
      ((starts.filter fun i => 1 < fermatStepsAtRank i (rank i)).card : ℝ) *
        ((H : ℝ) / Real.sqrt X) ^ (2 * r) +
      ((Nat.log 2 ⌊X ^ (3 / 5 : ℝ)⌋₊ + 1 : ℕ) : ℝ) * (3 * K * U / Real.sqrt X) := by
  refine sum_fermatRankExcess_rpow_on_le_of_relative_bins hX hU hr K H hH2 hbudget rank
    hrank hspan hdef ⌊X ^ (3 / 5 : ℝ)⌋₊ ?_ starts hstarts
  intro i hi
  let d := nthPrime (i + rank i) - nthPrime i
  have hd : (d : ℝ) = primeSpan i (rank i) := by
    unfold d primeSpan
    exact Nat.cast_sub (show nthPrime i ≤ nthPrime (i + rank i) from
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right _ _))
  rw [← hd]
  have hbound : d ≤ ⌊X ^ (3 / 5 : ℝ)⌋₊ := Nat.le_floor (hd.trans_le (hspan i hi))
  exact_mod_cast hbound.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < H))

/-- The finite excess moment is bounded by the work on the starts that
exceed one step at short spans and the sum of the uniform dyadic-bin bounds.
The deficit decay exponent is exactly `2r-1`. -/
theorem sum_fermatRankExcess_rpow_le_of_deficitMoments {X U r : ℝ} (hX : 2 < X)
    (hU : 0 ≤ U) (hr : 1 ≤ r) (K H : ℕ) (hH2 : 2 ≤ H)
    (hbudget : (K : ℝ) ≤ (H : ℝ) / (128 * Real.log X)) (rank : ℕ → ℕ)
    (hrank : ∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K)
    (hspan : ∀ i ∈ primeStartIndices X, primeSpan i (rank i) ≤ X ^ (3 / 5 : ℝ))
    (hdef : ∀ Y : ℕ, H ≤ Y → (Y : ℝ) ≤ X ^ (3 / 5 : ℝ) →
      ((fermatDeficitStarts X Y).card : ℝ) ≤ U * (Real.sqrt X / Y) ^ (2 * r - 1)) :
    ∑ i ∈ primeStartIndices X, (fermatRankExcess i (rank i) : ℝ) ^ r ≤
      (((primeStartIndices X).filter fun i => 1 < fermatStepsAtRank i (rank i)).card : ℝ) *
        ((H : ℝ) / Real.sqrt X) ^ (2 * r) +
      ((Nat.log 2 ⌊X ^ (3 / 5 : ℝ)⌋₊ + 1 : ℕ) : ℝ) * (3 * K * U / Real.sqrt X) :=
  sum_fermatRankExcess_rpow_on_le_of_deficitMoments hX hU hr K H hH2 hbudget rank hrank hspan hdef
    (primeStartIndices X) (fun _ hi => hi)

end FermatRank
