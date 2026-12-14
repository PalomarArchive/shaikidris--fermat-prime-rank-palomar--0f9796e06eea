module
public import FermatGridCorrection
@[expose] public section
namespace FermatRank
open MeasureTheory Set intervalIntegral
open scoped Interval BigOperators

/-- Continuous short-window mean square controls the actual grid exceptions,
with the discretization correction bounded by the interval length. -/
theorem grid_bad_sq_le_continuous_bounded (ℓ t : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hNM : ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ ≤ ⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1)
    (hN : Real.exp 1 ≤ (⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊:ℝ)) :
    let N := ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊
    let M := ⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1
    ((sourceGridBadStarts ℓ t δ).card:ℝ)*δ^2 ≤
      2 * (∫ x in (N:ℝ)..(M:ℝ),
        |continuousPrimeWindow x t - (t:ℝ)/Real.log x|^2) +
      2 * ((M-N:ℕ):ℝ)*((t:ℝ)/(N:ℝ))^2 := by
  dsimp only
  have hN0 : 0 < ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ := by
    have h : (0:ℝ) < (⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊:ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hN
    exact_mod_cast h
  have hsum := grid_normalization_sum_le
    ⌈((2:ℝ)^((ℓ:ℝ)/2))/2⌉₊ (⌊(2:ℝ)^((ℓ:ℝ)/2)⌋₊+1) t hN0
  have hbad := grid_bad_sq_le_continuous_integrable ℓ t δ hδ hNM hN
  nlinarith

#print axioms grid_bad_sq_le_continuous_bounded
end FermatRank
