module
public import FermatPrimePowerSummation
public import FermatRank.PrefixCutoff
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Log
@[expose] public section

/-!
# Actual unordered prime pairs and the bit-length prefix test

Each two-element subset is represented by the unique increasing pair of its
prime values. The scan width uses that pair's own product bit length.
-/

namespace FermatRank

open Finset
open scoped Classical


/-- Membership uses the real endpoints and the actual primality predicate. -/
theorem mem_dyadicPrimeValues_iff {X : ℝ} (hX : 0 ≤ X) (p : ℕ) :
    p ∈ dyadicPrimeValues X ↔ p.Prime ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ 2 * X := by
  rw [dyadicPrimeValues, mem_filter, mem_Ioc, Nat.floor_lt hX, Nat.le_floor_iff (by positivity : 0 ≤ 2 * X)]
  tauto

/-- The prime-value block has the same cardinality as the indexed starts. -/
theorem card_dyadicPrimeValues_eq (X : ℝ) (hX : 0 ≤ X) :
    (dyadicPrimeValues X).card = (primeStartIndices X).card := by
  have h : ((dyadicPrimeValues X).card : ℝ) = (primeStartIndices X).card := by
    simpa [dyadicPrimeValues, sum_const, nsmul_eq_mul] using
      (sum_primeStartIndices_eq_sum_prime_values hX (fun _ => (1 : ℝ))).symm
  exact_mod_cast h


/-- The unordered denominator is the binomial coefficient of the actual
prime count. -/
theorem card_unorderedDyadicPrimePairs (X : ℝ) :
    (unorderedDyadicPrimePairs X).card = (dyadicPrimeValues X).card.choose 2 :=
  card_powersetCard 2 _



/-- The hit condition is symmetric on the two factor values. -/
theorem fermatPairPrefixHit_comm (p q : ℕ) : fermatPairPrefixHit p q ↔ fermatPairPrefixHit q p := by
  simp only [fermatPairPrefixHit, fermatPairBits, add_comm p q, mul_comm p q]


private theorem pair_eq_two_of_mem {pair : Finset ℕ} (hcard : pair.card = 2) {p q : ℕ}
    (hp : p ∈ pair) (hq : q ∈ pair) (hneq : p ≠ q) : pair = {p, q} := by
  have hsub : ({p, q} : Finset ℕ) ⊆ pair := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  exact (eq_of_subset_of_card_le hsub (by rw [hcard, card_pair hneq])).symm

/-- The actual unordered hit count can be computed by summing over the
smaller prime and counting larger partners inside the same block. -/
theorem card_hitUnorderedDyadicPrimePairs_eq_sum (X : ℝ) :
    (hitUnorderedDyadicPrimePairs X).card = ∑ p ∈ dyadicPrimeValues X,
      ((dyadicPrimeValues X).filter (fun q => p < q ∧ fermatPairPrefixHit p q)).card := by
  classical
  let P := dyadicPrimeValues X
  let S := (P ×ˢ P).filter fun v => v.1 < v.2 ∧ fermatPairPrefixHit v.1 v.2
  let choosePair (v : ℕ × ℕ) : Finset ℕ := {v.1, v.2}
  have hpair : S.card = (hitUnorderedDyadicPrimePairs X).card := by
    apply card_bij (fun v _ => choosePair v)
    · intro v hv
      obtain ⟨hmem, hlt, hhit⟩ := mem_filter.mp hv
      obtain ⟨hp, hq⟩ := mem_product.mp hmem
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨?_, card_pair hlt.ne⟩, ?_⟩
      · intro x hx
        simp only [choosePair, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · exact ⟨v.1, by simp [choosePair], v.2, by simp [choosePair], hlt, hhit⟩
    · intro v hv w hw heq
      obtain ⟨_, hvlt, _⟩ := mem_filter.mp hv
      obtain ⟨_, hwlt, _⟩ := mem_filter.mp hw
      have hp : v.1 = w.1 ∨ v.1 = w.2 := by
        have hpv : v.1 ∈ choosePair v := by simp [choosePair]
        rw [heq] at hpv
        simpa [choosePair] using hpv
      have hq : v.2 = w.1 ∨ v.2 = w.2 := by
        have hqv : v.2 ∈ choosePair v := by simp [choosePair]
        rw [heq] at hqv
        simpa [choosePair] using hqv
      exact Prod.ext (by omega) (by omega)
    · intro pair ha
      obtain ⟨hm, p, hp, q, hq, hlt, hhit⟩ := mem_filter.mp ha
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hm
      refine ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨hsub hp, hsub hq⟩, hlt, hhit⟩, ?_⟩
      exact (pair_eq_two_of_mem hcard hp hq hlt.ne).symm
  rw [← hpair, card_eq_sum_ones, sum_filter]
  change (∑ v ∈ P ×ˢ P, if v.1 < v.2 ∧ fermatPairPrefixHit v.1 v.2 then 1 else 0) = _
  rw [sum_product]
  apply sum_congr rfl
  intro p _
  rw [card_eq_sum_ones, sum_filter]

end FermatRank
