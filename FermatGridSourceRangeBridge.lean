module
public import FermatGridDecaySource
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- Explicit fixed-length dyadic short-interval estimate, at the range and
error scale used by the selected grid. This is an analytic hypothesis. -/
def DyadicFixedLengthSourceEstimate (A : ℝ) : Prop :=
  ∀ᶠ ℓ : ℕ in atTop,
    let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
    let X := Y/2
    let E := Real.exp (-((Real.log X)^((1:ℝ)/4)))
    ∀ t : ℕ, X^((2:ℝ)/15+1/15) ≤ (t:ℝ) → (t:ℝ) ≤ X^((99:ℝ)/100) →
      ((sourceGridBadStarts ℓ t (A*(t:ℝ)*E)).card:ℝ) ≤ A*X*E

/-- The verified grid length range instantiates an explicit fixed-length
source estimate, including the rounding of its exceptional-count budget. -/
theorem dyadic_source_controls_reference_grid
    (D : ℕ) (C A : ℝ) (hC : 0 < C) (hA : 0 ≤ A)
    (hsource : DyadicFixedLengthSourceEstimate A) :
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
  filter_upwards [hsource,chosen_reference_grid_source_length_range D C hC] with ℓ hs hr
  dsimp only at hs hr ⊢
  intro t ht
  obtain ⟨hlo,hhi⟩ := hr t ht
  have hb := hs t hlo hhi
  have hceil : A*((2:ℝ)^((ℓ:ℝ)/2)/2)*
      Real.exp (-((Real.log ((2:ℝ)^((ℓ:ℝ)/2)/2))^((1:ℝ)/4))) ≤ (B ℓ:ℝ) := Nat.le_ceil _
  have : (((sourceGridBadStarts ℓ t
      (A*(t:ℝ)*Real.exp (-((Real.log ((2:ℝ)^((ℓ:ℝ)/2)/2))^((1:ℝ)/4))))).card):ℝ) ≤ B ℓ := hb.trans hceil
  exact_mod_cast this

#print axioms dyadic_source_controls_reference_grid
end FermatRank
