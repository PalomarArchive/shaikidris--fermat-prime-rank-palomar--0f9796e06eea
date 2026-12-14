module
public import FermatGridActualBudget
@[expose] public section
namespace FermatRank
open Finset Real
open scoped Classical

/-- Actual cutoff length is monotone in its prime start. -/
theorem prefix_length_monotone (ℓ : ℕ) :
    Monotone (fun p : ℕ => prefixCutoff ℓ p - p) := by
  intro p q hpq
  simp only [prefixCutoff]
  have hsubp : p + 2*(scanWidth ℓ+1) + Nat.sqrt (8*(scanWidth ℓ+1)*p-1) - p =
      2*(scanWidth ℓ+1) + Nat.sqrt (8*(scanWidth ℓ+1)*p-1) := by omega
  have hsubq : q + 2*(scanWidth ℓ+1) + Nat.sqrt (8*(scanWidth ℓ+1)*q-1) - q =
      2*(scanWidth ℓ+1) + Nat.sqrt (8*(scanWidth ℓ+1)*q-1) := by omega
  rw [hsubp,hsubq]
  apply Nat.add_le_add_left
  apply Nat.sqrt_le_sqrt
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpq) _

/-- Reference-cohort cutoff lengths lie in the explicit integer interval
obtained by applying the cutoff at the cohort's two endpoints. -/
theorem reference_prefix_lengths_bracketed (ℓ : ℕ) :
    let Y : ℝ := (2:ℝ)^((ℓ:ℝ)/2)
    let L : ℕ := ⌈Y / Real.sqrt 2⌉₊
    let U : ℕ := ⌈Y⌉₊
    ∀ i ∈ refPrimeIndices ℓ,
      prefixCutoff ℓ L - L ≤ prefixCutoff ℓ (nthPrime i) - nthPrime i ∧
      prefixCutoff ℓ (nthPrime i) - nthPrime i ≤ prefixCutoff ℓ U - U := by
  intro Y L U i hi
  have hi' : Y / Real.sqrt 2 ≤ (nthPrime i : ℝ) ∧ (nthPrime i : ℝ) < Y := by
    exact (Finset.mem_filter.mp hi).2
  have hlow : L ≤ nthPrime i := Nat.ceil_le.mpr hi'.1
  have hupp : nthPrime i ≤ U := by
    have : (nthPrime i : ℝ) ≤ (U:ℝ) := le_trans hi'.2.le (Nat.le_ceil Y)
    exact_mod_cast this
  exact ⟨prefix_length_monotone ℓ hlow, prefix_length_monotone ℓ hupp⟩

/-- The grid endpoints are derived from the reference cohort, so no separate
cutoff-length coverage hypothesis is needed. -/
theorem grid_bad_primes_le_reference_grid_budget
    (D ℓ : ℕ) (C δ : ℝ) (step B : ℕ) (hstep : 0 < step)
    (hbudget : ∀ i ∈ refPrimeIndices ℓ,
      δ+(step:ℝ)/Real.log (nthPrime i) ≤
        C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D)
    (hsource : ∀ t ∈ shiftedLengthGrid
      (prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊)
      (prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊) step,
      ((refPrimeIndices ℓ).filter fun i => δ < |primeWindowCount (nthPrime i) t -
        (t:ℝ)/Real.log (nthPrime i)|).card ≤ B) :
    let lo := prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))/Real.sqrt 2⌉₊
    let hi := prefixCutoff ℓ ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊ - ⌈((2:ℝ)^((ℓ:ℝ)/2))⌉₊
    (gridBadPrimes D C ℓ).card ≤ ((hi-lo)/step+2)*B := by
  apply grid_bad_primes_le_shifted_grid_budget D ℓ C δ _ _ step B hstep
  · exact reference_prefix_lengths_bracketed ℓ
  · exact hbudget
  · exact hsource

#print axioms prefix_length_monotone
#print axioms reference_prefix_lengths_bracketed
#print axioms grid_bad_primes_le_reference_grid_budget
end FermatRank
