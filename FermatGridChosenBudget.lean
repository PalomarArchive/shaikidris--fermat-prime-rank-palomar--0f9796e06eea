module
public import FermatGridSpacingGrowth
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- The actual exceptional-set bound with the spacing choice and its growth
conditions discharged. The fixed-grid input remains explicit. -/
theorem eventually_grid_bad_primes_le_chosen_reference_grid
    (D : ℕ) (C : ℝ) (hC : 0 < C) (B : ℕ → ℕ)
    (hsource : ∀ᶠ ℓ : ℕ in atTop, let T := C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D
      let step := ⌊T*Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2)/2⌋₊
      ∀ t ∈ shiftedLengthGrid
        (prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊)
        (prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊) step,
      ((refPrimeIndices ℓ).filter fun i => T/2 < |primeWindowCount (nthPrime i) t -
        (t:ℝ)/Real.log (nthPrime i)|).card ≤ B ℓ) :
    ∀ᶠ ℓ : ℕ in atTop,
    let T := C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D
    let step := ⌊T*Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2)/2⌋₊
    let lo := prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊
    let hi := prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊
    (gridBadPrimes D C ℓ).card ≤ ((hi-lo)/step+2)*B ℓ := by
  filter_upwards [reference_grid_spacing_growth D C hC,hsource] with ℓ hg hs
  exact grid_bad_primes_le_chosen_reference_grid D ℓ C (B ℓ) hg.1 hg.2.1 hg.2.2 hs

#print axioms eventually_grid_bad_primes_le_chosen_reference_grid
end FermatRank
