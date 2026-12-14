module
public import FermatGridSourceThreshold
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- Raising the discrepancy threshold can only shrink the bad-start set. -/
theorem source_grid_bad_starts_antitone (ℓ t : ℕ) (δ η : ℝ) (h : η ≤ δ) :
    sourceGridBadStarts ℓ t δ ⊆ sourceGridBadStarts ℓ t η := by
  intro p hp
  obtain ⟨hrange,hbad⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hrange,lt_of_le_of_lt h hbad⟩

/-- The source-form stretched-exponential exception bound controls the
polynomially many reference-prime grid exceptions. -/
theorem source_decay_controls_polynomial_prime_grid
    (D : ℕ) (C A : ℝ) (hC : 0 < C) (hA : 0 ≤ A) (B : ℕ → ℕ)
    (hsource : ∀ᶠ ℓ : ℕ in atTop,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let T := C*Real.sqrt Y/(Real.log Y)^D
      let step := ⌊T*Real.log (Y/Real.sqrt 2)/2⌋₊
      ∀ t ∈ shiftedLengthGrid
        (prefixCutoff ℓ ⌈Y/Real.sqrt 2⌉₊ - ⌈Y/Real.sqrt 2⌉₊)
        (prefixCutoff ℓ ⌈Y⌉₊ - ⌈Y⌉₊) step,
        (sourceGridBadStarts ℓ t
          (A*(t:ℝ)*Real.exp (-((Real.log (Y/2))^((1:ℝ)/4))))).card ≤ B ℓ) :
    ∀ᶠ ℓ : ℕ in atTop,
      ((gridBadPrimes D C ℓ).card:ℝ) ≤
        ((44/C)*((ℓ:ℝ)+8)^(D+2)+2)*(B ℓ:ℝ) := by
  apply integer_source_controls_polynomial_prime_grid D C hC B
  filter_upwards [hsource,source_error_below_reference_grid_threshold D C A hC hA] with ℓ hs he
  dsimp only at hs he ⊢
  intro t ht
  exact (Finset.card_le_card (source_grid_bad_starts_antitone ℓ t _ _ (he t ht))).trans (hs t ht)

#print axioms source_grid_bad_starts_antitone
#print axioms source_decay_controls_polynomial_prime_grid
end FermatRank
