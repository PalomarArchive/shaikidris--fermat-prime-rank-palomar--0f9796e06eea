module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Basic
@[expose] public section

/-! # Charging marked blocks to nearby exceptional integers -/

namespace FermatRank

open Finset

private theorem div_eq_of_block {b w n : ℕ} (hw : 0 < w)
    (hl : b*w ≤ n) (hu : n < (b+1)*w) : n/w = b :=
  Nat.le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hw).2 hu))
    ((Nat.le_div_iff_mul_le hw).2 hl)

/-- A full block with a marked witness contains at least `t+1` weaker
exceptional integers if each witness persists by distance `t`.
The first and last block labels account for the two boundary clips. -/
theorem marked_divBlocks_card_sub_two_mul_le {lo hi w t : ℕ}
    (hw : 0 < w) (ht : 2*t+1 ≤ w)
    (strong weak : Finset ℕ) (hstrong : strong ⊆ Icc lo hi)
    (persist : ∀ n ∈ strong, ∀ m ∈ Icc lo hi, n ≤ m+t → m ≤ n+t → m ∈ weak) :
    ((strong.image fun n => n/w).card - 2) * (t+1) ≤ weak.card := by
  let marks := strong.image fun n => n/w
  let interior := (marks.erase (lo/w)).erase (hi/w)
  have hcard : marks.card - 2 ≤ interior.card := by
    have hleft := pred_card_le_card_erase (s := marks) (a := lo/w)
    have hright := pred_card_le_card_erase (s := marks.erase (lo/w)) (a := hi/w)
    dsimp [interior]
    omega
  have hblock (b : ℕ) (hb : b ∈ interior) : t+1 ≤ (weak.filter fun m => m/w=b).card := by
    obtain ⟨hr, hbm⟩ := mem_erase.mp hb
    obtain ⟨hl, hbm'⟩ := mem_erase.mp hbm
    obtain ⟨n, hn, hnB⟩ := mem_image.mp hbm'
    obtain ⟨hnl, hnr⟩ := mem_Icc.mp (hstrong hn)
    have hlo : lo/w < b := lt_of_le_of_ne (by rw [← hnB]; exact Nat.div_le_div_right hnl) hl.symm
    have hhi : b < hi/w := lt_of_le_of_ne (by rw [← hnB]; exact Nat.div_le_div_right hnr) hr
    have hd (m : ℕ) (hm : m/w=b) : m ∈ Icc lo hi := by
      apply mem_Icc.mpr
      constructor
      · by_contra! h
        have H := Nat.div_le_div_right (show m ≤ lo from h.le) (c := w)
        omega
      · by_contra! h
        have H := Nat.div_le_div_right (show hi ≤ m from h.le) (c := w)
        omega
    have hnlo : b*w ≤ n := (Nat.le_div_iff_mul_le hw).1 hnB.ge
    have hnhi : n < (b+1)*w := (Nat.div_lt_iff_lt_mul hw).1 (by omega)
    by_cases hroom : n+t < (b+1)*w
    · have hs : Icc n (n+t) ⊆ weak.filter (fun m => m/w=b) := by
        intro m hm
        obtain ⟨hma, hmb⟩ := mem_Icc.mp hm
        have hdiv := div_eq_of_block hw (hnlo.trans hma) (hmb.trans_lt hroom)
        exact mem_filter.mpr ⟨persist n hn m (hd m hdiv) (by omega) hmb, hdiv⟩
      exact (show t+1 = (Icc n (n+t)).card by rw [Nat.card_Icc]; omega).le.trans (card_le_card hs)
    · have hsplit : (b+1)*w = b*w+w := by rw [Nat.add_mul, Nat.one_mul]
      have hleft : b*w ≤ n-t := by omega
      have hnt : t ≤ n := by omega
      have hs : Icc (n-t) n ⊆ weak.filter (fun m => m/w=b) := by
        intro m hm
        obtain ⟨hma, hmb⟩ := mem_Icc.mp hm
        have hdiv := div_eq_of_block hw (hleft.trans hma) (hmb.trans_lt hnhi)
        exact mem_filter.mpr ⟨persist n hn m (hd m hdiv) (by omega) (by omega), hdiv⟩
      exact (show t+1 = (Icc (n-t) n).card by rw [Nat.card_Icc]; omega).le.trans (card_le_card hs)
  change (marks.card-2)*(t+1) ≤ _
  calc
    _ ≤ interior.card*(t+1) := Nat.mul_le_mul_right _ hcard
    _ = ∑ _b ∈ interior, (t+1) := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ b ∈ interior, (weak.filter fun n => n/w=b).card := sum_le_sum hblock
    _ = (weak.filter fun n => n/w ∈ interior).card := sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ _ := card_filter_le _ _

end FermatRank
