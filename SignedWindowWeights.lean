module
public import SignedWindowReciprocal

@[expose] public section

/-!
# Both signs in the triangular shift pool

The total off-diagonal mass is at most d²/w. At a fixed source, the
usable mass is exactly its total overlap with the other sources.
-/

namespace PrimeShifts
open Finset

/-- Nonzero signed multiples of w strictly shorter than d. -/
def signedWindowShifts (d w : ℕ) : Finset ℤ :=
  forwardWindowShifts d w ∪ (forwardWindowShifts d w).image (fun h => -h)

/-- Triangular mass of one integer displacement. -/
def triangleMass (d : ℕ) (h : ℤ) : ℕ := ((d : ℤ) - |h|).toNat

/-- Either sign fits the same allowed radius. -/
theorem signed_window_shifts_admissible (d w : ℕ) (D : ℝ) (hD : (d : ℝ) ≤ D) :
    AdmissibleShifts D (signedWindowShifts d w) := by
  intro h hh
  rcases mem_union.mp hh with hp | hn
  · exact forward_window_shifts_admissible d w D hD h hp
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    simpa using forward_window_shifts_admissible d w D hD j hj

/-- The diagonal mass does not enter the list budget. -/
theorem signed_triangle_total_le (d w : ℕ) (hw : 0 < w) :
    ∑ h ∈ signedWindowShifts d w, (triangleMass d h : ℝ) ≤ (d:ℝ)^2 / w := by
  let J := forwardWindowShifts d w
  have hpos : ∀ h ∈ J, 0 < h :=
    fun _ hh => (mem_Ico.mp (mem_filter.mp hh).1).1
  have hd : Disjoint J (J.image (fun h => -h)) := by
    rw [disjoint_left]
    intro h hh hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact (not_lt_of_ge (neg_nonpos.mpr (hpos j hj).le)) (hpos _ hh)
  have he : (∑ h ∈ J, (triangleMass d h : ℝ)) =
      ∑ j ∈ range ((d-1)/w), ((d:ℝ) - ((j:ℝ)+1)*w) := by
    rw [← Nat.cast_sum, forward_window_shift_sum_multiples d w hw, Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    unfold triangleMass
    rw [abs_of_nonneg (by positivity : 0 ≤ (((j+1)*w : ℕ) : ℤ))]
    exact window_weight_cast d w j hw hj
  unfold signedWindowShifts
  rw [sum_union hd, sum_image (by intro a _ b _ h; exact neg_injective h)]
  simp only [triangleMass, abs_neg]
  change (∑ h ∈ J, (triangleMass d h : ℝ)) + (∑ h ∈ J, (triangleMass d h : ℝ)) ≤ _
  rw [← two_mul, he]
  exact twice_sum_triangular_weights_le _ _ _ (by positivity)

private theorem offdiag_overlap (d w : ℕ) (p q : ℤ) (hpq : p ≠ q) :
    residueWindowOverlap d w p q =
      if q-p ∈ signedWindowShifts d w then triangleMass d (q-p) else 0 := by
  have hf (x y : ℤ) (h : x < y) : residueWindowOverlap d w x y =
      if y-x ∈ signedWindowShifts d w then triangleMass d (y-x) else 0 := by
    rw [residue_window_overlap_forward _ _ _ _ h.le]
    have hn : y-x ∉ (forwardWindowShifts d w).image (fun j => -j) := by
      intro hy
      obtain ⟨j,hj,he⟩ := mem_image.mp hy
      have hj' := (mem_Ico.mp (mem_filter.mp hj).1).1
      omega
    have hm : (w : ℤ) ∣ y-x ↔ x % (w : ℤ) = y % (w : ℤ) := Int.modEq_iff_dvd.symm
    simp only [signedWindowShifts, mem_union, hn, or_false]
    simp only [forwardWindowShifts, mem_filter,
      mem_Ico, hm, triangleMass, abs_of_pos (sub_pos.mpr h)]
    split_ifs <;> omega
  rcases lt_or_gt_of_ne hpq with h | h
  · exact hf p q h
  rw [residue_window_overlap_symm, hf q p h]
  have hneg : ∀ j : ℤ, -j ∈ signedWindowShifts d w ↔ j ∈ signedWindowShifts d w := by
    intro j
    simp [signedWindowShifts, neg_eq_iff_eq_neg, or_comm]
  rw [show p-q = -(q-p) by ring]
  simp only [hneg, triangleMass, abs_neg]

/-- The masses of exactly the signed displacements with an available
target, plus d for the source itself, give the entire overlap sum. -/
theorem signed_triangle_per_source (A : Finset ℤ) (d w : ℕ) (p : ℤ) (hp : p ∈ A) :
    (∑ q ∈ A, residueWindowOverlap d w p q) = d +
      ∑ h ∈ signedWindowShifts d w, if p+h ∈ A then triangleMass d h else 0 := by
  let J := signedWindowShifts d w
  have hne (j : ℤ) (hj : j ∈ J) : j ≠ 0 :=
    (signed_window_shifts_admissible d w d le_rfl j hj).1
  rw [← add_sum_erase A _ hp, residue_window_overlap_diag]
  congr 1
  calc
    _ = ∑ q ∈ A.erase p, if q-p ∈ J then triangleMass d (q-p) else 0 :=
      sum_congr rfl fun q hq => offdiag_overlap d w p q (mem_erase.mp hq).1.symm
    _ = ∑ h ∈ J, if p+h ∈ A then triangleMass d h else 0 := by
      rw [← sum_filter, ← sum_filter]
      refine sum_bij (fun q _ => q-p) ?_ ?_ ?_ (by intros; rfl)
      · intro q hq
        obtain ⟨he,hj⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨hj, by simpa using (mem_erase.mp he).2⟩
      · intros; omega
      · intro j hj
        obtain ⟨hJ,ha⟩ := mem_filter.mp hj
        have hj0 := hne j hJ
        exact ⟨p+j, mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,ha⟩, by simpa using hJ⟩, by omega⟩

end PrimeShifts
