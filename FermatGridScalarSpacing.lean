module
public import FermatGridGeometry
@[expose] public section
namespace FermatRank
open Finset Real
open scoped Classical

/-- A single lower endpoint controls the logarithms of all reference primes. -/
theorem reference_cohort_log_lower (ℓ : ℕ) (i : ℕ) (hi : i ∈ refPrimeIndices ℓ) :
    Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2) ≤ Real.log (nthPrime i) := by
  have hb : ((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2 ≤ (nthPrime i:ℝ) := (Finset.mem_filter.mp hi).2.1
  have hpos : 0 < ((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2 := by positivity
  exact Real.log_le_log hpos hb

/-- The reference cohort's left endpoint exceeds one once its bit index exceeds one. -/
theorem reference_cohort_left_log_pos (ℓ : ℕ) (hℓ : 1 < ℓ) :
    0 < Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2) := by
  have hpow : (2:ℝ)^((ℓ:ℝ)/2) ≠ 0 := ne_of_gt (by positivity)
  have hsqrt : Real.sqrt (2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  rw [Real.log_div hpow hsqrt, Real.sqrt_eq_rpow, Real.log_rpow (by norm_num),
    Real.log_rpow (by norm_num)]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : (1:ℝ) < ℓ := by exact_mod_cast hℓ
  nlinarith

/-- One scalar spacing bound implies the per-prime interpolation budget. -/
theorem reference_grid_scalar_spacing
    (D ℓ : ℕ) (C δ : ℝ) (step : ℕ)
    (hlog : 0 < Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2))
    (hscalar : δ + (step:ℝ)/Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2) ≤
      C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D) :
    ∀ i ∈ refPrimeIndices ℓ,
      δ+(step:ℝ)/Real.log (nthPrime i) ≤
        C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D := by
  intro i hi
  have hcmp := reference_cohort_log_lower ℓ i hi
  have hdiv : (step:ℝ)/Real.log (nthPrime i) ≤
      (step:ℝ)/Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg step) hlog hcmp
  linarith

/-- The reference-grid exception bound with a scalar spacing condition. -/
theorem grid_bad_primes_le_reference_grid_scalar_budget
    (D ℓ : ℕ) (C δ : ℝ) (step B : ℕ) (hstep : 0 < step)
    (hℓ : 1 < ℓ)
    (hscalar : δ + (step:ℝ)/Real.log (((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2) ≤
      C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D)
    (hsource : ∀ t ∈ shiftedLengthGrid
      (prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊)
      (prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊) step,
      ((refPrimeIndices ℓ).filter fun i => δ < |primeWindowCount (nthPrime i) t -
        (t:ℝ)/Real.log (nthPrime i)|).card ≤ B) :
    let lo := prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊
    let hi := prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊
    (gridBadPrimes D C ℓ).card ≤ ((hi-lo)/step+2)*B := by
  exact grid_bad_primes_le_reference_grid_budget D ℓ C δ step B hstep
    (reference_grid_scalar_spacing D ℓ C δ step (reference_cohort_left_log_pos ℓ hℓ) hscalar) hsource

#print axioms reference_cohort_left_log_pos
#print axioms reference_cohort_log_lower
#print axioms reference_grid_scalar_spacing
#print axioms grid_bad_primes_le_reference_grid_scalar_budget
end FermatRank
