module
public import FermatPrimeGapCharging
@[expose] public section

/-!
# Inverting prime counts at the actual starting prime

A half-open prime count with a real right endpoint exactly detects whether
the prescribed successor falls before or at that endpoint.
-/

namespace FermatRank

/-- Number of primes in `(p, p + y]` at a natural left endpoint. -/
noncomputable def primeSuccessorCount (p : ℕ) (y : ℝ) : ℕ :=
  Nat.primeCounting ⌊(p : ℝ) + y⌋₊ - Nat.primeCounting p

private theorem nthPrime_le_iff_lt_primeCounting_floor {z : ℝ} (hz : 0 ≤ z) (i : ℕ) :
    (nthPrime i : ℝ) ≤ z ↔ i < Nat.primeCounting ⌊z⌋₊ := by
  have h : Nat.primeCounting ⌊z⌋₊ ≤ i ↔ z < (nthPrime i : ℝ) := by
    unfold Nat.primeCounting Nat.primeCounting' nthPrime
    rw [Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime]
    exact Nat.lt_iff_add_one_le.symm.trans (Nat.floor_lt hz)
  simpa only [not_lt, not_le] using (not_congr h).symm

/-- The span reaches distance at most `y` exactly when `(p,p+y]` contains
at least as many primes as the prescribed successor rank. -/
theorem primeSpan_le_iff_le_primeSuccessorCount (i k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    primeSpan i k ≤ y ↔ k ≤ primeSuccessorCount (nthPrime i) y := by
  let p := nthPrime i
  have hp : Nat.primeCounting p = i + 1 := by
    unfold p Nat.primeCounting Nat.primeCounting' nthPrime
    exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime i
  have hm : Nat.primeCounting p ≤ Nat.primeCounting ⌊(p : ℝ) + y⌋₊ :=
    Nat.monotone_primeCounting (Nat.le_floor (le_add_of_nonneg_right hy))
  change (nthPrime (i + k) : ℝ) - p ≤ y ↔ k ≤ primeSuccessorCount p y
  rw [sub_le_iff_le_add', nthPrime_le_iff_lt_primeCounting_floor (by positivity)]
  unfold primeSuccessorCount
  rw [hp] at hm ⊢
  omega

/-- Two prime-count tests bracket the actual span about a chosen centre.
A lower comparison point to the left of the start needs no count test. -/
theorem abs_primeSpan_sub_le_of_count_bracket (i k : ℕ) (m ε : ℝ) (hm : 0 ≤ m) (hε : 0 ≤ ε)
    (hlo : 0 ≤ m - ε → primeSuccessorCount (nthPrime i) (m - ε) < k)
    (hhi : k ≤ primeSuccessorCount (nthPrime i) (m + ε)) : |primeSpan i k - m| ≤ ε := by
  have hu := (primeSpan_le_iff_le_primeSuccessorCount i k (add_nonneg hm hε)).2 hhi
  have hl : m - ε ≤ primeSpan i k := by
    by_cases h : 0 ≤ m - ε
    · exact (lt_of_not_ge (fun hspan => (hlo h).not_ge
        ((primeSpan_le_iff_le_primeSuccessorCount i k h).1 hspan))).le
    · exact (le_of_not_ge h).trans (primeSpan_nonneg i k)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end FermatRank
