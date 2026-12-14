module
public import FermatGridScalarSpacing
@[expose] public section
namespace FermatRank
open Finset Real
open scoped Classical

/-- An explicit integer spacing and half-threshold satisfy the interpolation
budget whenever the scalar threshold-log product is at least two. -/
theorem choose_reference_grid_spacing (T J : ℝ)
    (hT : 0 < T) (hJ : 0 < J) (hlarge : 2 ≤ T*J) :
    let step : ℕ := ⌊T*J/2⌋₊
    0 < step ∧ T/2 + (step:ℝ)/J ≤ T := by
  have hz : 0 ≤ T*J/2 := by positivity
  have hone : (1:ℝ) ≤ T*J/2 := by linarith
  have hstep : 1 ≤ ⌊T*J/2⌋₊ := (Nat.le_floor_iff hz).2 (by simpa using hone)
  have hle : (⌊T*J/2⌋₊:ℝ) ≤ T*J/2 := Nat.floor_le hz
  refine ⟨by omega, ?_⟩
  have hdiv := div_le_div_of_nonneg_right hle hJ.le
  have heq : (T*J/2)/J = T/2 := by field_simp
  rw [heq] at hdiv
  linarith

/-- With the chosen spacing, the actual exceptional-set estimate requires
only the fixed-grid source bound and a scalar growth condition. -/
theorem grid_bad_primes_le_chosen_reference_grid
    (D ℓ : ℕ) (C : ℝ) (B : ℕ) (hℓ : 1 < ℓ)
    (hT : 0 < C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D)
    (hlarge : 2 ≤ (C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D) *
      Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2))
    (hsource : let T := C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D
      let step := ⌊T*Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2)/2⌋₊
      ∀ t ∈ shiftedLengthGrid
        (prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊)
        (prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊) step,
      ((refPrimeIndices ℓ).filter fun i => T/2 < |primeWindowCount (nthPrime i) t -
        (t:ℝ)/Real.log (nthPrime i)|).card ≤ B) :
    let T := C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D
    let step := ⌊T*Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2)/2⌋₊
    let lo := prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊
    let hi := prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊
    (gridBadPrimes D C ℓ).card ≤ ((hi-lo)/step+2)*B := by
  let T := C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D
  let J := Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2)
  have hJ : 0 < J := reference_cohort_left_log_pos ℓ hℓ
  have hc := choose_reference_grid_spacing T J hT hJ hlarge
  exact grid_bad_primes_le_reference_grid_scalar_budget D ℓ C (T/2) ⌊T*J/2⌋₊ B hc.1 hℓ hc.2 hsource

#print axioms choose_reference_grid_spacing
#print axioms grid_bad_primes_le_chosen_reference_grid
end FermatRank
