module
public import FermatGridSourceBudget
public import FermatGridNormalization
@[expose] public section
namespace FermatRank
open Finset Real
open scoped Classical

/-- The paper's actual exceptional reference-prime set is controlled by
uniform fixed-grid exceptions once the cutoff lengths are bracketed. -/
theorem grid_bad_primes_le_shifted_grid_budget
    (D ℓ : ℕ) (C δ : ℝ) (lo hi step B : ℕ) (hstep : 0 < step)
    (htarget : ∀ i ∈ refPrimeIndices ℓ,
      lo ≤ prefixCutoff ℓ (nthPrime i) - nthPrime i ∧
      prefixCutoff ℓ (nthPrime i) - nthPrime i ≤ hi)
    (hbudget : ∀ i ∈ refPrimeIndices ℓ,
      δ+(step:ℝ)/Real.log (nthPrime i) ≤
        C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D)
    (hsource : ∀ t ∈ shiftedLengthGrid lo hi step,
      ((refPrimeIndices ℓ).filter fun i => δ < |primeWindowCount (nthPrime i) t -
        (t:ℝ)/Real.log (nthPrime i)|).card ≤ B) :
    (gridBadPrimes D C ℓ).card ≤ ((hi-lo)/step+2)*B := by
  have hprefix : ∀ i ∈ refPrimeIndices ℓ, nthPrime i ≤ prefixCutoff ℓ (nthPrime i) := by
    intro i hi
    simp only [prefixCutoff]
    omega
  have hlog : ∀ i ∈ refPrimeIndices ℓ, 0 < Real.log (nthPrime i) := by
    intro i hi
    have hp : Nat.Prime (nthPrime i) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hp2 : (1:ℝ) < nthPrime i := by exact_mod_cast hp.one_lt
    exact Real.log_pos hp2
  let target := fun i => prefixCutoff ℓ (nthPrime i) - nthPrime i
  let threshold := C*Real.sqrt ((2:ℝ)^((ℓ:ℝ)/2))/(Real.log ((2:ℝ)^((ℓ:ℝ)/2)))^D
  have hset : gridBadPrimes D C ℓ =
      (refPrimeIndices ℓ).filter (fun i => threshold < |primeWindowCount (nthPrime i) (target i) -
        (target i:ℝ)/Real.log (nthPrime i)|) := by
    ext i
    simp only [gridBadPrimes, Finset.mem_filter]
    constructor <;> rintro ⟨hi, hh⟩ <;> refine ⟨hi, ?_⟩
    · simpa only [target,threshold,primeWindowCount,Nat.add_sub_of_le (hprefix i hi)] using hh
    · simpa only [target,threshold,primeWindowCount,Nat.add_sub_of_le (hprefix i hi)] using hh
  rw [hset]
  exact shifted_grid_controls_variable_windows_of_uniform_bound
    (refPrimeIndices ℓ) nthPrime target lo hi step hstep δ (fun _ => threshold) B
    hlog htarget hbudget hsource

#print axioms grid_bad_primes_le_shifted_grid_budget
end FermatRank
