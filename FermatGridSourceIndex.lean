module
public import FermatGridSourcePower
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- Integer starts in the dyadic source range whose fixed-length prime
count has discrepancy above the selected threshold. -/
noncomputable def sourceGridBadStarts (ℓ t : ℕ) (δ : ℝ) : Finset ℕ :=
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  (Finset.Icc ⌈Y/2⌉₊ ⌊Y⌋₊).filter (fun p =>
    δ < |primeWindowCount p t - (t:ℝ)/Real.log p|)

/-- The map from a reference-prime index to its prime injects the actual
fixed-length bad-index set into the dyadic integer-start bad set. -/
theorem reference_bad_indices_le_integer_starts (ℓ t : ℕ) (δ : ℝ) :
    ((refPrimeIndices ℓ).filter fun i => δ < |primeWindowCount (nthPrime i) t -
      (t:ℝ)/Real.log (nthPrime i)|).card ≤ (sourceGridBadStarts ℓ t δ).card := by
  classical
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let S := (refPrimeIndices ℓ).filter fun i => δ < |primeWindowCount (nthPrime i) t -
      (t:ℝ)/Real.log (nthPrime i)|
  have hinj : Function.Injective nthPrime := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have hsub : S.image nthPrime ⊆ sourceGridBadStarts ℓ t δ := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨href,hbad⟩ := Finset.mem_filter.mp hi
    have href' : Y/Real.sqrt 2 ≤ (nthPrime i:ℝ) ∧ (nthPrime i:ℝ) < Y :=
      (Finset.mem_filter.mp href).2
    have hY : 0 ≤ Y := by dsimp [Y]; positivity
    have hs2 : Real.sqrt (2:ℝ) ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
    have hlow : Y/2 ≤ (nthPrime i:ℝ) :=
      (div_le_div_of_nonneg_left hY (by positivity) hs2).trans href'.1
    have hlow' : ⌈Y/2⌉₊ ≤ nthPrime i := Nat.ceil_le.mpr hlow
    have hupp' : nthPrime i ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hY).2 href'.2.le
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hlow',hupp'⟩,hbad⟩
  calc
    S.card = (S.image nthPrime).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ (sourceGridBadStarts ℓ t δ).card := Finset.card_le_card hsub

/-- A uniform fixed-length bound for integer starts feeds directly into the
polynomial reference-prime exceptional-set budget. -/
theorem integer_source_controls_polynomial_prime_grid
    (D : ℕ) (C : ℝ) (hC : 0 < C) (B : ℕ → ℕ)
    (hsource : ∀ᶠ ℓ : ℕ in atTop,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let T := C*Real.sqrt Y/(Real.log Y)^D
      let step := ⌊T*Real.log (Y/Real.sqrt 2)/2⌋₊
      ∀ t ∈ shiftedLengthGrid
        (prefixCutoff ℓ ⌈Y/Real.sqrt 2⌉₊ - ⌈Y/Real.sqrt 2⌉₊)
        (prefixCutoff ℓ ⌈Y⌉₊ - ⌈Y⌉₊) step,
        (sourceGridBadStarts ℓ t (T/2)).card ≤ B ℓ) :
    ∀ᶠ ℓ : ℕ in atTop,
      ((gridBadPrimes D C ℓ).card:ℝ) ≤
        ((44/C)*((ℓ:ℝ)+8)^(D+2)+2)*(B ℓ:ℝ) := by
  apply eventually_grid_bad_primes_polynomial_budget D C hC B
  filter_upwards [hsource] with ℓ hs
  dsimp only at hs ⊢
  intro t ht
  exact (reference_bad_indices_le_integer_starts ℓ t _).trans (hs t ht)

#print axioms integer_source_controls_polynomial_prime_grid
#print axioms reference_bad_indices_le_integer_starts
end FermatRank
