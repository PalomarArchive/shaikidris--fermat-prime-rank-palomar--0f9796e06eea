module
public import FermatGridSourceIndex
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- Finite deterministic second-moment bound for the actual source-window
exception set. The sum is over all integer starts, and no analytic estimate
is asserted here. -/
theorem source_grid_bad_count_sq_le (ℓ t : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    ((sourceGridBadStarts ℓ t δ).card:ℝ) * δ^2 ≤
      ∑ p ∈ Finset.Icc ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ ⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊,
        |primeWindowCount p t - (t:ℝ)/Real.log p|^2 := by
  classical
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let S : Finset ℕ := Finset.Icc ⌈Y/2⌉₊ ⌊Y⌋₊
  let f : ℕ → ℝ := fun p => |primeWindowCount p t - (t:ℝ)/Real.log p|
  have hsub : sourceGridBadStarts ℓ t δ ⊆ S := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  calc
    _ = ∑ p ∈ sourceGridBadStarts ℓ t δ, δ^2 := by simp
    _ ≤ ∑ p ∈ sourceGridBadStarts ℓ t δ, (f p)^2 := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' : δ < f p := (Finset.mem_filter.mp hp).2
      have hprod : 0 ≤ (f p-δ)*(f p+δ) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    _ ≤ ∑ p ∈ S, (f p)^2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp hnot
      exact sq_nonneg _
    _ = _ := by rfl

/-- A mean-square upper bound implies the corresponding exceptional-start
count whenever the threshold is positive. -/
theorem source_grid_bad_count_le_of_mean_square (ℓ t : ℕ) (δ B : ℝ)
    (hδ : 0 < δ)
    (hmean : (∑ p ∈ Finset.Icc ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ ⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊,
      |primeWindowCount p t - (t:ℝ)/Real.log p|^2) ≤ B*δ^2) :
    ((sourceGridBadStarts ℓ t δ).card:ℝ) ≤ B := by
  have h := (source_grid_bad_count_sq_le ℓ t δ hδ.le).trans hmean
  nlinarith [sq_pos_of_pos hδ]

#print axioms source_grid_bad_count_sq_le
#print axioms source_grid_bad_count_le_of_mean_square
end FermatRank
