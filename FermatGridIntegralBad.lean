module
public import FermatGridIntegralSum
@[expose] public section
namespace FermatRank
open MeasureTheory Set intervalIntegral
open scoped Interval BigOperators

/-- Continuous mean-square control transfers to the actual exceptional-start
count, with the explicit normalization correction and no prime-distribution
assumption hidden in the conclusion. -/
theorem grid_bad_sq_le_continuous (ℓ t : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hNM : ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ ≤ ⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1)
    (hN : Real.exp 1 ≤ (⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊:ℝ))
    (hi : ∀ p ∈ Finset.Ico ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ (⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1),
      IntervalIntegrable (fun x : ℝ => |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2)
        volume (p:ℝ) ((p:ℝ)+1)) :
    ((sourceGridBadStarts ℓ t δ).card:ℝ)*δ^2 ≤
      2 * (∫ x in (⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊:ℝ)..((⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1:ℕ):ℝ),
        |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2) +
      2 * (∑ p ∈ Finset.Ico ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ (⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1), ((t:ℝ)/(p:ℝ))^2) := by
  have h := grid_mean_square_le_continuous
    ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ (⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1) t hNM hN hi
  have hset : Finset.Ico ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ (⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1) =
      Finset.Icc ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ ⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊ := by
    ext p
    simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
  have hbad := source_grid_bad_count_sq_le ℓ t δ hδ
  rw [← hset] at hbad
  exact hbad.trans h

#print axioms grid_bad_sq_le_continuous
end FermatRank
