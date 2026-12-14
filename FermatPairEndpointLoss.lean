module
public import FermatUnorderedPairs
public import FermatSpanOverlap
@[expose] public section

/-!
# The exact right endpoint of an unordered-pair partner count

Clipping a forward prime count at `2X` only affects starts in the last
window length. A finite count bounds the total loss.
-/

namespace FermatRank

open Finset
open scoped Classical

/-- Larger partners in the actual block whose span is at most `y`. -/
noncomputable def dyadicPartnersInSpan (X : ℝ) (p : ℕ) (y : ℝ) : Finset ℕ :=
  (dyadicPrimeValues X).filter (fun q => p < q ∧ (q : ℝ) - p ≤ y)

private theorem card_primes_Ioc_eq_primeCounting_sub {p b : ℕ} (hp : p ≤ b) :
    ((Ioc p b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting p := by
  have hset : (Ioc p b).filter Nat.Prime = Nat.primesLE b \ Nat.primesLE p := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨hla, hra⟩, ha⟩ => ⟨⟨hra, ha⟩, fun hb => hla.not_ge hb.1⟩,
      fun ⟨⟨hra, ha⟩, hnot⟩ => ⟨⟨lt_of_not_ge (fun hb => hnot ⟨hb, ha⟩), hra⟩, ha⟩⟩
  rw [hset, card_sdiff_of_subset (Nat.primesLE_mono hp), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

/-- A forward prime count at a nonnegative real length has the exact
finite prime-value interpretation. -/
theorem primeSuccessorCount_eq_card_primeValues (p : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    primeSuccessorCount p y = ((Ioc p ⌊(p : ℝ) + y⌋₊).filter Nat.Prime).card := by
  unfold primeSuccessorCount
  exact (card_primes_Ioc_eq_primeCounting_sub (Nat.le_floor (le_add_of_nonneg_right hy))).symm

/-- Trivial size bound on the forward prime count. -/
theorem primeSuccessorCount_le_ceil (p : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    primeSuccessorCount p y ≤ ⌈y⌉₊ := by
  rw [primeSuccessorCount_eq_card_primeValues p hy]
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Ioc]
  have hf : (⌊(p : ℝ) + y⌋₊ : ℝ) ≤ (p + ⌈y⌉₊ : ℕ) := by
    exact (Nat.floor_le (by positivity)).trans (by rw [Nat.cast_add]; exact add_le_add le_rfl (Nat.le_ceil y))
  have hn : ⌊(p : ℝ) + y⌋₊ ≤ p + ⌈y⌉₊ := by exact_mod_cast hf
  omega

/-- Partner counting on the block clips the proposed real forward length
at precisely the right endpoint. -/
theorem card_dyadicPartnersInSpan_eq_clipped {X y : ℝ} (hX : 0 ≤ X) (hy : 0 ≤ y) {p : ℕ}
    (hp : p ∈ dyadicPrimeValues X) :
    (dyadicPartnersInSpan X p y).card = primeSuccessorCount p (min y (2 * X - p)) := by
  obtain ⟨_, hpLeft, hpRight⟩ := (mem_dyadicPrimeValues_iff hX p).1 hp
  have hz : 0 ≤ min y (2 * X - p) := le_min hy (sub_nonneg.mpr hpRight)
  rw [primeSuccessorCount_eq_card_primeValues p hz]
  congr 1
  ext q
  have hcut : (p : ℝ) + min y (2 * X - p) = min ((p : ℝ) + y) (2 * X) := by
    rw [add_min]
    congr 1
    ring
  rw [dyadicPartnersInSpan, mem_filter, mem_dyadicPrimeValues_iff hX q, mem_filter, mem_Ioc,
    Nat.le_floor_iff (show 0 ≤ (p : ℝ) + min y (2 * X - p) by positivity), hcut, le_min_iff]
  constructor
  · rintro ⟨⟨hq, _, hright⟩, hlt, hlen⟩
    exact ⟨⟨hlt, (sub_le_iff_le_add'.1 hlen), hright⟩, hq⟩
  · rintro ⟨⟨hlt, hlen, hright⟩, hq⟩
    exact ⟨⟨hq, hpLeft.trans (Nat.cast_lt.mpr hlt), hright⟩, hlt, (sub_le_iff_le_add'.2 hlen)⟩

/-- The clipped count is bounded by the full forward count. -/
theorem card_dyadicPartnersInSpan_le {X y : ℝ} (hX : 0 ≤ X) (hy : 0 ≤ y) {p : ℕ}
    (hp : p ∈ dyadicPrimeValues X) : (dyadicPartnersInSpan X p y).card ≤ primeSuccessorCount p y := by
  rw [card_dyadicPartnersInSpan_eq_clipped hX hy hp]
  apply primeSuccessorCount_le_of_window le_rfl
  exact add_le_add le_rfl (min_le_left _ _)

/-- At most `(⌈H⌉+1)⌈H⌉` pairs are lost by clipping proposed lengths at
`2X` when every proposed length is at most `H ≤ X`. -/
theorem sum_dyadic_partner_endpoint_loss {X H : ℝ} (hX : 0 ≤ X) (hH0 : 0 ≤ H) (hH : H ≤ X)
    (w : ℕ → ℝ) (hw : ∀ p ∈ dyadicPrimeValues X, 0 ≤ w p ∧ w p ≤ H) :
    (∑ p ∈ dyadicPrimeValues X, (primeSuccessorCount p (w p) : ℝ)) -
      (∑ p ∈ dyadicPrimeValues X, ((dyadicPartnersInSpan X p (w p)).card : ℝ)) ≤
        ((⌈H⌉₊ : ℝ) + 1) * ⌈H⌉₊ := by
  let P := dyadicPrimeValues X
  let E := P.filter (fun p : ℕ => 2 * X - H < (p : ℝ))
  let loss (p : ℕ) := (primeSuccessorCount p (w p) : ℝ) - (dyadicPartnersInSpan X p (w p)).card
  have hz : 0 ≤ 2 * X - H := by linarith
  have hcard : (E.card : ℝ) ≤ (⌈H⌉₊ : ℝ) + 1 := by
    have hsub : E ⊆ Ioc ⌊2 * X - H⌋₊ ⌊2 * X⌋₊ := by
      intro p hp
      obtain ⟨hpP, hpE⟩ := mem_filter.mp hp
      have hr := ((mem_dyadicPrimeValues_iff hX p).1 hpP).2.2
      exact mem_Ioc.mpr ⟨(Nat.floor_lt hz).2 hpE, Nat.le_floor hr⟩
    calc
      _ ≤ ((Ioc ⌊2 * X - H⌋₊ ⌊2 * X⌋₊).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ = (⌊2 * X⌋₊ : ℝ) - (⌊2 * X - H⌋₊ : ℝ) := by
        rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
      _ ≤ H + 1 := by linarith only [Nat.floor_le (show 0 ≤ 2 * X by positivity), Nat.lt_floor_add_one (2 * X - H)]
      _ ≤ _ := add_le_add (Nat.le_ceil H) le_rfl
  have hOnly : ∑ p ∈ E, loss p = ∑ p ∈ P, loss p := by
    apply sum_subset (filter_subset _ _)
    intro p hp ht
    have hleft : (p : ℝ) ≤ 2 * X - H := le_of_not_gt (fun h => ht (mem_filter.mpr ⟨hp, h⟩))
    have hclip : w p ≤ 2 * X - (p : ℝ) := by linarith [(hw p hp).2]
    dsimp [loss]
    rw [card_dyadicPartnersInSpan_eq_clipped hX (hw p hp).1 hp, min_eq_left hclip, sub_self]
  have hpoint (p : ℕ) (hp : p ∈ E) : loss p ≤ (⌈H⌉₊ : ℝ) := by
    have hpP := (mem_filter.mp hp).1
    calc
      _ ≤ (primeSuccessorCount p (w p) : ℝ) := sub_le_self _ (Nat.cast_nonneg _)
      _ ≤ _ := Nat.cast_le.mpr ((primeSuccessorCount_le_ceil p (hw p hpP).1).trans
        (Nat.ceil_mono (hw p hpP).2))
  change ((∑ p ∈ P, (primeSuccessorCount p (w p) : ℝ)) -
    (∑ p ∈ P, ((dyadicPartnersInSpan X p (w p)).card : ℝ))) ≤ _
  rw [← sum_sub_distrib]
  change (∑ p ∈ P, loss p) ≤ _
  rw [← hOnly]
  calc
    _ ≤ ∑ _p ∈ E, (⌈H⌉₊ : ℝ) := sum_le_sum hpoint
    _ = (E.card : ℝ) * ⌈H⌉₊ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)

end FermatRank
