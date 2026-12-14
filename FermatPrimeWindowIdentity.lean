module
public import FermatGridGlobalSource
@[expose] public section
namespace FermatRank
open Finset Real Filter
open scoped Classical Topology

/-- Lean's natural prime-count difference is exactly the number of primes
in the source theorem's half-open window (p,p+t]. -/
theorem prime_window_count_eq_primes_in_Ioc (p t : ℕ) :
    primeWindowCount p t = (((Finset.Ioc p (p+t)).filter Nat.Prime).card:ℝ) := by
  classical
  have hsub : Nat.primesLE p ⊆ Nat.primesLE (p+t) := by
    intro q hq
    simp only [Nat.mem_primesLE] at hq ⊢
    exact ⟨hq.1.trans (Nat.le_add_right _ _),hq.2⟩
  have heq : Nat.primesLE (p+t) \ Nat.primesLE p =
      (Finset.Ioc p (p+t)).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hq,hprime⟩,hnot⟩
      refine ⟨⟨?_,hq⟩,hprime⟩
      by_contra h
      exact hnot ⟨by omega,hprime⟩
    · rintro ⟨⟨hlo,hhi⟩,hprime⟩
      refine ⟨⟨hhi,hprime⟩,?_⟩
      rintro ⟨hle,_⟩
      omega
  have hcard := Finset.card_sdiff_of_subset hsub
  rw [heq, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcard
  unfold primeWindowCount
  exact_mod_cast hcard.symm

/-- The natural-count subtraction becomes ordinary subtraction on the real
line, matching the source's displayed prime-count difference. -/
theorem prime_window_count_eq_real_difference (p t : ℕ) :
    primeWindowCount p t = (Nat.primeCounting (p+t):ℝ) - (Nat.primeCounting p:ℝ) := by
  unfold primeWindowCount
  rw [Nat.cast_sub (Nat.monotone_primeCounting (Nat.le_add_right p t))]

#print axioms prime_window_count_eq_primes_in_Ioc
#print axioms prime_window_count_eq_real_difference
end FermatRank
