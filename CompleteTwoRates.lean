module
public import SignedListSampling
public import PrimeShifts.Definitions
@[expose] public section

/-!
# Complete coverage with two different local densities

The two boundary strips together require only a half-rate hit bound.
The proof retains the factor two in the logarithmic budget.
-/

namespace PrimeShifts
open Finset Real

/-- Full coverage for an arbitrary pool of shifts. All probabilities are
computed using the same pool. The proof chooses at most k distinct shifts. -/
theorem exists_full_list_two_rates {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A B : Finset α) (J : Finset β) (hit : β → Finset α) (k : ℕ) (b : ℝ)
    (hJ : 0 < J.card)
    (hall : ∀ p ∈ A, (J.card : ℝ) * (b/2) ≤ (J.filter (fun j => p ∈ hit j)).card)
    (hinner : ∀ p ∈ A, p ∉ B →
      (J.card : ℝ) * b ≤ (J.filter (fun j => p ∈ hit j)).card)
    (hbudget : (A.card : ℝ) * exp (-(k:ℝ)*b) +
      (B.card : ℝ) * exp (-(k:ℝ)*(b/2)) < 1) :
    ∃ H : Finset β, H ⊆ J ∧ H.card ≤ k ∧ ∀ p ∈ A, ∃ j ∈ H, p ∈ hit j := by
  classical
  let u (p : α) := if p ∈ B then b / 2 else b
  have hj : 0 < (J.card:ℝ) := by exact_mod_cast hJ
  have ht : ∑ _j ∈ J, 1 / (J.card : ℝ) ≤ 1 := by
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hj.ne']
  have hu (p : α) (hp : p ∈ A) :
      u p ≤ ∑ j ∈ J, if p ∈ hit j then 1 / (J.card:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ hj, mul_comm]
    unfold u
    split
    · exact hall p hp
    · exact hinner p hp ‹_›
  obtain ⟨H,hH,hk,hm⟩ := exists_list_le_sum_exp A J hit (fun _ => 1 / (J.card:ℝ)) u
    (fun _ _ => by positivity) ht hu k
  have hsum : ∑ p ∈ A, exp (-(k:ℝ)*u p) < 1 := by
    refine lt_of_le_of_lt ?_ hbudget
    calc
      _ ≤ ∑ p ∈ A, (exp (-(k:ℝ)*b) +
          if p ∈ B then exp (-(k:ℝ)*(b/2)) else 0) := by
        apply sum_le_sum
        intro p _
        by_cases hp : p ∈ B
        · simp only [u,hp,ite_true]; exact le_add_of_nonneg_left (exp_pos _).le
        · simp [u,hp]
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
  have h0 : (A \ H.biUnion hit).card < 1 := by exact_mod_cast hm.trans_lt hsum
  have hsub : A ⊆ H.biUnion hit := sdiff_eq_empty_iff_subset.mp
    (card_eq_zero.mp (by omega))
  exact ⟨H,hH,hk,fun p hp => mem_biUnion.mp (hsub hp)⟩

/-- The actual threshold of (2.1) works already at finite radius
whenever N ≤ 4R² and at most 2R sources are in the boundary strips. -/
theorem two_rate_budget (N E R b : ℝ) (k : ℕ)
    (hN : 0 ≤ N) (hE : 0 ≤ E) (hR : 0 ≤ R) (hb : 0 < b)
    (hsize : N ≤ 4*R^2) (hedge : E ≤ 2*R)
    (hk : 2 * log (4*(R+1)) / b ≤ (k:ℝ)) :
    N * exp (-(k:ℝ)*b) + E * exp (-(k:ℝ)*(b/2)) < 1 := by
  have h := (div_le_iff₀ hb).mp hk
  have ht : exp (-(k:ℝ)*(b/2)) ≤ 1/(4*(R+1)) := by
    rw [one_div, ← exp_log (show 0 < 4*(R+1) by positivity), ← exp_neg, exp_le_exp]
    linarith
  have ht2 : exp (-(k:ℝ)*b) ≤ (1/(4*(R+1)))^2 := by
    rw [show -(k:ℝ)*b = -(k:ℝ)*(b/2) + -(k:ℝ)*(b/2) by ring, exp_add, sq]
    exact mul_self_le_mul_self (exp_pos _).le ht
  refine lt_of_le_of_lt (add_le_add
    (mul_le_mul hsize ht2 (exp_pos _).le (hN.trans hsize))
    (mul_le_mul hedge ht (exp_pos _).le (hE.trans hedge))) ?_
  field_simp
  nlinarith [sq_nonneg R]

end PrimeShifts
