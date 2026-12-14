module
public import FermatGridSourceRangeBridge
public import FermatGridLowerTwoFifths
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- Explicit fixed-length dyadic short-interval estimate, restricted to the two-fifths through three-quarters
length range that contains the selected grid. This is an analytic hypothesis. -/
def DyadicSquareScaleSourceEstimate (A : ℝ) : Prop :=
  ∀ᶠ ℓ : ℕ in atTop,
    let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
    let X := Y/2
    let E := Real.exp (-((Real.log X)^((1:ℝ)/4)))
    ∀ t : ℕ, X^((2:ℝ)/5) ≤ (t:ℝ) → (t:ℝ) ≤ X^((3:ℝ)/4) →
      ((sourceGridBadStarts ℓ t (A*(t:ℝ)*E)).card:ℝ) ≤ A*X*E

/-- The verified grid length range instantiates an explicit fixed-length
source estimate, including the rounding of its exceptional-count budget. -/
theorem square_source_controls_reference_grid
    (D : ℕ) (C A : ℝ) (hC : 0 < C) (hA : 0 ≤ A)
    (hsource : DyadicSquareScaleSourceEstimate A) :
    ∀ᶠ ℓ : ℕ in atTop,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let X := Y/2
      let E := Real.exp (-((Real.log X)^((1:ℝ)/4)))
      ((gridBadPrimes D C ℓ).card:ℝ) ≤
        ((44/C)*((ℓ:ℝ)+8)^(D+2)+2)*(⌈A*X*E⌉₊:ℝ) := by
  let B : ℕ → ℕ := fun ℓ =>
    let X : ℝ := (2:ℝ)^((ℓ:ℝ)/2)/2
    ⌈A*X*Real.exp (-((Real.log X)^((1:ℝ)/4)))⌉₊
  apply source_decay_controls_polynomial_prime_grid D C A hC hA B
  filter_upwards [hsource,reference_grid_lower_two_fifths_power,
    chosen_reference_grid_upper_three_quarters D C hC] with ℓ hs hlo hhi
  dsimp only at hs hlo hhi ⊢
  intro t ht
  have hlow := hlo _ t ht
  have hupp := hhi t ht
  have hb := hs t hlow hupp
  have hceil : A*((2:ℝ)^((ℓ:ℝ)/2)/2)*
      Real.exp (-((Real.log ((2:ℝ)^((ℓ:ℝ)/2)/2))^((1:ℝ)/4))) ≤ (B ℓ:ℝ) := Nat.le_ceil _
  have : (((sourceGridBadStarts ℓ t
      (A*(t:ℝ)*Real.exp (-((Real.log ((2:ℝ)^((ℓ:ℝ)/2)/2))^((1:ℝ)/4))))).card):ℝ) ≤ B ℓ := hb.trans hceil
  exact_mod_cast this

#print axioms square_source_controls_reference_grid
end FermatRank
