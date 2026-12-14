module
public import PrimeShifts.WindowEnergyReal
@[expose] public section

/-!
# Reciprocal window masses

Every source p has a set of d position-residue incidences. Its overlap mass
is the sum, over all q, of the number of incidences shared with q. Discrete
Cauchy-Schwarz bounds the sum of the reciprocals using just the set of
available incidences. This keeps the individual masses needed by signed
sampling, including the diagonal contribution of each source.
-/

namespace PrimeShifts

open Finset

/-- The reciprocal inequality for an arbitrary finite incidence system.
The universe B may contain positions that no source occupies. -/
theorem sum_reciprocal_overlap_le {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (W : α → Finset β) (d : ℕ)
    (hsub : ∀ p ∈ A, W p ⊆ B) (hcard : ∀ p ∈ A, (W p).card = d) :
    ∑ p ∈ A, (d : ℝ)^2 / (∑ q ∈ A, ((W p ∩ W q).card : ℝ)) ≤ B.card := by
  classical
  let f (v : β) := ((A.filter (fun p => v ∈ W p)).card : ℝ)
  have hf (v : β) : f v = ∑ q ∈ A, if v ∈ W q then (1 : ℝ) else 0 := by
    simp [f]
  have hp (p : α) (ha : p ∈ A) : ∀ v ∈ W p, 0 < f v := by
    intro v hv
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨p, mem_filter.mpr ⟨ha, hv⟩⟩)
  have hm (p : α) :
      ∑ v ∈ W p, f v = ∑ q ∈ A, ((W p ∩ W q).card : ℝ) := by
    simp_rw [hf]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have he : (W p).filter (fun v => v ∈ W q) = W p ∩ W q := by
      ext v
      simp
    rw [he]
  calc
    _ ≤ ∑ p ∈ A, ∑ v ∈ W p, 1 / f v := by
      apply sum_le_sum
      intro p ha
      simpa only [sum_const, nsmul_eq_mul, hcard p ha, mul_one, one_pow, hm] using
        sq_sum_div_le_sum_sq_div (W p) (fun _ => (1 : ℝ)) (hp p ha)
    _ = ∑ p ∈ A, ∑ v ∈ B, if v ∈ W p then 1 / f v else 0 := by
      refine sum_congr rfl fun p ha => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub p ha)]
    _ ≤ ∑ _v ∈ B, (1 : ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro v _
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]
      change f v / f v ≤ 1
      exact div_self_le_one _
    _ = _ := by simp

/-- A discrete window labelled with its source's residue. -/
def signedWindow (d w : ℕ) (p : ℤ) : Finset (ℤ × ℤ) :=
  (Ico p (p + d)) ×ˢ {p % (w : ℤ)}

/-- The overlap of labelled windows counts the triangular weight, with
zero assigned to pairs from different residue classes. -/
theorem signedWindow_inter_card (d w : ℕ) (p q : ℤ) :
    (signedWindow d w p ∩ signedWindow d w q).card = residueWindowOverlap d w p q := by
  unfold residueWindowOverlap
  split_ifs with he
  · have h : signedWindow d w p ∩ signedWindow d w q =
        (Ico p (p + d) ∩ Ico q (q + d)) ×ˢ {q % (w : ℤ)} := by
      ext ⟨x,y⟩
      simp only [signedWindow, mem_inter, mem_product, mem_singleton, he]
      tauto
    simp [h]
  · apply card_eq_zero.mpr
    ext ⟨x,y⟩
    simp only [signedWindow, mem_inter, mem_product, mem_singleton, notMem_empty, iff_false]
    exact fun h => he (h.1.2.symm.trans h.2.2)

/-- Discrete signed-window analogue of the reciprocal integral bound, with
the occupied support bounded by its interval length times the totient. -/
theorem signed_window_reciprocal_bound (A : Finset ℤ) (a b : ℤ) (d w : ℕ)
    (hw : 0 < w) (hA : ∀ p ∈ A, a ≤ p ∧ p < b)
    (hred : ∀ p ∈ A, w.Coprime ((p % (w : ℤ)).toNat)) :
    ∑ p ∈ A, (d : ℝ)^2 / (∑ q ∈ A, (residueWindowOverlap d w p q : ℝ)) ≤
      ((Ico a (b + (d : ℤ))).card : ℝ) * w.totient := by
  let V := Ico a (b + (d : ℤ))
  let R := A.image fun p => p % (w : ℤ)
  have hsub : ∀ p ∈ A, signedWindow d w p ⊆ V ×ˢ R := by
    intro p hp z hz
    obtain ⟨hz1, hz2⟩ := mem_product.mp hz
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hz1
    obtain ⟨h₃,h₄⟩ := hA p hp
    refine mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [mem_singleton.mp hz2]
    exact mem_image_of_mem _ hp
  have hc : ∀ p ∈ A, (signedWindow d w p).card = d := by
    intro p _
    simpa only [inter_self, residue_window_overlap_diag] using signedWindow_inter_card d w p p
  have h := sum_reciprocal_overlap_le A (V ×ˢ R) (signedWindow d w) d hsub hc
  simp only [signedWindow_inter_card, card_product, Nat.cast_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (occupied_reduced_residue_card_le A w hw hred)) (by positivity))

end PrimeShifts
