module
public import FermatGridChosenBudget
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- The rounded spacing loses at most a factor of four when its unrounded
threshold-log product is at least four. -/
theorem chosen_spacing_lower_bound (T J : ℝ) (hlarge : 4 ≤ T*J) :
    T*J/4 ≤ (⌊T*J/2⌋₊:ℝ) := by
  have hh := Nat.lt_floor_add_one (T*J/2)
  linarith

/-- Quantitative grid size in terms of its actual endpoint span and the
chosen threshold-log product. -/
theorem chosen_grid_card_le (lo hi : ℕ) (T J : ℝ) (hlarge : 4 ≤ T*J) :
    ((shiftedLengthGrid lo hi ⌊T*J/2⌋₊).card:ℝ) ≤
      ((hi-lo:ℕ):ℝ)/(T*J/4)+2 := by
  let step : ℕ := ⌊T*J/2⌋₊
  have hden : 0 < T*J/4 := by linarith
  have hstep : T*J/4 ≤ (step:ℝ) := chosen_spacing_lower_bound T J hlarge
  have hprod : (((hi-lo)/step:ℕ):ℝ)*(step:ℝ) ≤ ((hi-lo:ℕ):ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (hi-lo) step
  have hdiv : (((hi-lo)/step:ℕ):ℝ) ≤ ((hi-lo:ℕ):ℝ)/(T*J/4) := by
    apply (le_div_iff₀ hden).2
    exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans hprod
  have hcard : ((shiftedLengthGrid lo hi step).card:ℝ) ≤ (((hi-lo)/step+2:ℕ):ℝ) := by
    exact_mod_cast shifted_grid_card_le lo hi step
  push_cast at hcard
  exact hcard.trans (by linarith)

/-- The quotient in the existing exceptional-set budget obeys the same
unrounded spacing bound. -/
theorem chosen_grid_quotient_le (lo hi : ℕ) (T J : ℝ) (hlarge : 4 ≤ T*J) :
    (((hi-lo)/⌊T*J/2⌋₊+2:ℕ):ℝ) ≤ ((hi-lo:ℕ):ℝ)/(T*J/4)+2 := by
  let step : ℕ := ⌊T*J/2⌋₊
  have hden : 0 < T*J/4 := by linarith
  have hstep : T*J/4 ≤ (step:ℝ) := chosen_spacing_lower_bound T J hlarge
  have hprod : (((hi-lo)/step:ℕ):ℝ)*(step:ℝ) ≤ ((hi-lo:ℕ):ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (hi-lo) step
  have hdiv : (((hi-lo)/step:ℕ):ℝ) ≤ ((hi-lo:ℕ):ℝ)/(T*J/4) := by
    apply (le_div_iff₀ hden).2
    exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans hprod
  change (((hi-lo)/step+2:ℕ):ℝ) ≤ _
  push_cast
  linarith

#print axioms chosen_grid_quotient_le

/-- The factor-four lower bound holds eventually for the manuscript's
threshold and lower-endpoint logarithm. -/
theorem chosen_spacing_lower_bound_eventually (D : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ ℓ : ℕ in atTop,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let T := C*Real.sqrt Y/(Real.log Y)^D
      let J := Real.log (Y/Real.sqrt 2)
      T*J/4 ≤ (⌊T*J/2⌋₊:ℝ) := by
  filter_upwards [reference_grid_spacing_growth D (C/2) (by positivity)] with ℓ hh
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let T : ℝ := C*Real.sqrt Y/(Real.log Y)^D
  let J : ℝ := Real.log (Y/Real.sqrt 2)
  have heq : (C/2)*Real.sqrt Y/(Real.log Y)^D*J = T*J/2 := by dsimp [T]; ring
  have hh' := hh.2.2
  change 2 ≤ (C/2)*Real.sqrt Y/(Real.log Y)^D*J at hh'
  rw [heq] at hh'
  exact chosen_spacing_lower_bound T J (by linarith)

/-- The selected reference grid has the explicit endpoint-span bound
at every sufficiently large bit index. -/
theorem chosen_reference_grid_card_eventually (D : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ ℓ : ℕ in atTop,
      let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
      let T := C*Real.sqrt Y/(Real.log Y)^D
      let J := Real.log (Y/Real.sqrt 2)
      let lo := prefixCutoff ℓ ⌈Y/Real.sqrt 2⌉₊ - ⌈Y/Real.sqrt 2⌉₊
      let hi := prefixCutoff ℓ ⌈Y⌉₊ - ⌈Y⌉₊
      ((shiftedLengthGrid lo hi ⌊T*J/2⌋₊).card:ℝ) ≤ ((hi-lo:ℕ):ℝ)/(T*J/4)+2 := by
  filter_upwards [reference_grid_spacing_growth D (C/2) (by positivity)] with ℓ hh
  let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
  let T : ℝ := C*Real.sqrt Y/(Real.log Y)^D
  let J : ℝ := Real.log (Y/Real.sqrt 2)
  have heq : (C/2)*Real.sqrt Y/(Real.log Y)^D*J = T*J/2 := by dsimp [T]; ring
  have hh' := hh.2.2
  change 2 ≤ (C/2)*Real.sqrt Y/(Real.log Y)^D*J at hh'
  rw [heq] at hh'
  exact chosen_grid_card_le _ _ T J (by linarith)

#print axioms chosen_reference_grid_card_eventually
#print axioms chosen_spacing_lower_bound
#print axioms chosen_grid_card_le
#print axioms chosen_spacing_lower_bound_eventually
end FermatRank
