module
public import FermatFullDeficitRH

@[expose] public section

/-! # The effective height of a multiplicative window

A coefficient divided by the window width decays like
`1 / (1 + d |Im ρ|)`. Squaring before summing saves the logarithms that
would be lost by charging the full truncation height.
-/

namespace FermatRank
open Filter Finset
open scoped Classical

noncomputable def fermatHeightWeight (d t : ℝ) : ℝ := 1 / (1+d*|t|)

theorem fermatHeightWeight_nonneg {d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    0 ≤ fermatHeightWeight d t := by unfold fermatHeightWeight; positivity

private theorem weight_square_telescope {d t : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    {n : ℕ} (hn : (n:ℝ) ≤ |t|) :
    d*(fermatHeightWeight d t)^2 ≤
      2*(fermatHeightWeight d n - fermatHeightWeight d (n+1:ℕ)) := by
  have hw : fermatHeightWeight d t ≤ fermatHeightWeight d n := by
    unfold fermatHeightWeight
    rw [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (fermatHeightWeight_nonneg hd.le t) hw 2) hd.le).trans ?_
  unfold fermatHeightWeight
  simp only [Nat.cast_add,Nat.cast_one,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hd' hd.le,
    show 0 ≤ d^2*(n:ℝ) by positivity]

/-- The bound requires a local mass bound for intervals of width two.
The height parameter enters only through that bound. -/
theorem fermatHeightWeight_sq_sum_le (s : Finset ℂ) (m : ℂ → ℝ)
    {T d A : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hA : 0 ≤ A)
    (hm : ∀ p ∈ s, 0 ≤ m p) (ht : ∀ p ∈ s, |p.im| ≤ T)
    (hl : ∀ t : ℝ, |t| ≤ T+1 → ∀ u : Finset ℂ, u ⊆ s →
      (∀ p ∈ u, |t-p.im| < 1) → (∑ p ∈ u, m p) ≤ A) :
    d * (∑ p ∈ s, (fermatHeightWeight d p.im)^2*m p) ≤ 4*A := by
  let g (p : ℂ) := ⌊|p.im|⌋₊
  let N := ⌊T⌋₊+1
  let f (n : ℕ) := fermatHeightWeight d n
  have hmap : ∀ p ∈ s, g p ∈ range N :=
    fun p hp => mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (ht p hp)))
  have hf (n : ℕ) : 0 ≤ f n-f (n+1) := by
    unfold f fermatHeightWeight
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    rw [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      abs_of_nonneg (Nat.cast_nonneg (n+1) : (0:ℝ) ≤ ↑(n+1:ℕ))]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ n)) hd.le)
  have hmass (n : ℕ) (_hn : n ∈ range N) :
      (∑ p ∈ s.filter (fun p => g p = n), m p) ≤ 2*A := by
    let u := s.filter (fun p => g p = n)
    by_cases he : u.Nonempty
    · obtain ⟨p,hp⟩ := he
      have hu (z : ℂ) (hz : z ∈ u) : (n:ℝ) ≤ |z.im| ∧ |z.im| < (n:ℝ)+1 := by
        rw [← (mem_filter.mp hz).2]
        exact ⟨Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩
      have hnT := (hu p hp).1.trans (ht p (mem_filter.mp hp).1)
      rw [← sum_filter_add_sum_filter_not u (fun p => 0 ≤ p.im) m, two_mul]
      apply add_le_add
      · refine hl n ?_ _ ((filter_subset _ _).trans (filter_subset _ _)) ?_
        · rw [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]; linarith
        · intro z hz
          obtain ⟨hz,hz'⟩ := mem_filter.mp hz
          have hh := hu z hz
          rw [abs_of_nonneg hz'] at hh
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · refine hl (-(n:ℝ)) ?_ _ ((filter_subset _ _).trans (filter_subset _ _)) ?_
        · rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]; linarith
        · intro z hz
          obtain ⟨hz,hz'⟩ := mem_filter.mp hz
          have hh := hu z hz
          rw [abs_of_neg (lt_of_not_ge hz')] at hh
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · change ∑ p ∈ u, m p ≤ _
      rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
      positivity
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  calc
    _ ≤ ∑ n ∈ range N, 4*A*(f n-f (n+1)) := by
      apply sum_le_sum
      intro n hn
      rw [mul_sum]
      calc
        _ ≤ ∑ p ∈ s.filter (fun p => g p = n), (2*(f n-f (n+1)))*m p := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hp,he⟩ := mem_filter.mp hp
          have hnp : (n:ℝ) ≤ |p.im| := by rw [← he]; exact Nat.floor_le (abs_nonneg _)
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (weight_square_telescope hd hd' hnp) (hm p hp)
        _ ≤ _ := by
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left (hmass n hn)
            (mul_nonneg (by norm_num) (hf n))).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, sum_range_sub']
      have hf₀ : f 0 = 1 := by simp [f,fermatHeightWeight]
      rw [hf₀]
      exact mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (fermatHeightWeight_nonneg hd.le _))

end FermatRank
