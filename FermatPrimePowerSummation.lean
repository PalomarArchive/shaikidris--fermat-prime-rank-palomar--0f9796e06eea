module
public import FermatFiniteTail
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
@[expose] public section

/-!
# Power-weighted sums on the actual prime starts

The summation-by-parts identity uses the count in `(X,t]` at every real
endpoint `t` in the dyadic block.
-/

namespace FermatRank

open Finset MeasureTheory

/-- A sum over actual prime starts reindexes to the prime values in the
corresponding interval of natural numbers. -/
theorem sum_primeStartIndices_eq_sum_prime_values {X : ℝ} (hX : 0 ≤ X) (f : ℕ → ℝ) :
    ∑ i ∈ primeStartIndices X, f (nthPrime i) =
      ∑ p ∈ (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime, f p := by
  refine sum_bij (fun i _ => nthPrime i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hleft, hright⟩ := (mem_primeStartIndices_iff hX i).1 hi
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, Nat.le_floor hright⟩, Nat.prime_nth_prime _⟩
    exact (Nat.floor_lt hX).2 hleft
  · intro i _ j _ heq
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq
  · intro p hp
    obtain ⟨hm, hpPrime⟩ := mem_filter.mp hp
    obtain ⟨hpLeft, hpRight⟩ := mem_Ioc.mp hm
    let i := Nat.count Nat.Prime p
    have hi : nthPrime i = p := Nat.nth_count hpPrime
    refine ⟨i, (mem_primeStartIndices_iff hX i).2 ?_, hi⟩
    rw [hi]
    exact ⟨(Nat.floor_lt hX).1 hpLeft, (Nat.cast_le.mpr hpRight).trans
      (Nat.floor_le (by positivity))⟩

private theorem sum_primeBlockIndicator {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Icc 0 b, (if Nat.Prime j ∧ a < j then (1 : ℝ) else 0) =
      (Nat.primeCounting b : ℝ) - Nat.primeCounting a := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have heq : (Icc 0 b).filter (fun j => Nat.Prime j ∧ a < j) = Nat.primesLE b \ Nat.primesLE a := by
    ext j
    simp only [mem_filter, mem_Icc, zero_le, true_and, mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨hb, hp, ha⟩
      exact ⟨⟨hb, hp⟩, fun h => ha.not_ge h.1⟩
    · rintro ⟨⟨hb, hp⟩, hnot⟩
      exact ⟨hb, hp, lt_of_not_ge (fun ha => hnot ⟨ha, hp⟩)⟩
  rw [heq, card_sdiff_of_subset (Nat.primesLE_mono hab), Nat.cast_sub]
  · rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  · exact card_le_card (Nat.primesLE_mono hab)

/-- Abel summation for a power of the prime value over all prescribed starts. -/
theorem sum_primeStartIndices_rpow_eq_abel {X : ℝ} (hX : 0 < X) (s : ℝ) :
    ∑ i ∈ primeStartIndices X, (nthPrime i : ℝ) ^ s =
      (2 * X) ^ s * ((Nat.primeCounting ⌊2 * X⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
        ∫ t in X..(2 * X), s * t ^ (s - 1) *
          ((Nat.primeCounting ⌊t⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) := by
  let c (n : ℕ) : ℝ := if Nat.Prime n ∧ ⌊X⌋₊ < n then 1 else 0
  let f (t : ℝ) : ℝ := t ^ s
  have hXX : X ≤ 2 * X := by linarith
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc X (2 * X)) :
      HasDerivAt f (s * t ^ (s - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (hX.trans_le ht.1).ne')
  have hInt : IntegrableOn (deriv f) (Set.Icc X (2 * X)) := by
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := (hX.trans_le ht.1).ne'
    have hcont : ContinuousAt (fun u : ℝ => s * u ^ (s - 1)) t :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht0))
    exact hcont.continuousWithinAt.congr (fun u hu => (hdiff u hu).deriv) (hdiff t ht).deriv
  have hAbel := sum_mul_eq_sub_sub_integral_mul c hX.le hXX
    (fun t ht => (hdiff t ht).differentiableAt) hInt
  have hweights : ∑ j ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f j * c j =
      ∑ j ∈ (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime, f j := by
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    rcases mem_Ioc.mp hj with ⟨hleft, _⟩
    by_cases hp : Nat.Prime j <;> simp [c, hleft, hp]
  have hC (t : ℝ) (ht : X ≤ t) : ∑ j ∈ Icc 0 ⌊t⌋₊, c j =
      ((Nat.primeCounting ⌊t⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) :=
    sum_primeBlockIndicator (Nat.floor_mono ht)
  rw [hweights, hC (2 * X) hXX, hC X le_rfl, sub_self, mul_zero, sub_zero,
    ← intervalIntegral.integral_of_le hXX] at hAbel
  rw [sum_primeStartIndices_eq_sum_prime_values hX.le (fun j => f j)]
  change (∑ j ∈ (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime, f j) = _
  rw [hAbel]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hXX] at ht
  dsimp only
  rw [(hdiff t ht).deriv, hC t ht.1]

end FermatRank
