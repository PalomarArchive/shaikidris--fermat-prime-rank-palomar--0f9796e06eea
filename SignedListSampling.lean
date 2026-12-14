module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

/-!
# One common finite list from a weighted pool

Induct on the number of remaining draws, evaluating the miss probability
for each surviving source. A shift of at most average cost can be chosen at
every step. A repeated choice costs no extra element in the final set.
-/

namespace PrimeShifts
open Finset Real

/-- Weighted draws with replacement admit a deterministic list whose
number of uncovered sources is at most the sum of the exponential miss
bounds. Unallocated probability can be assigned to a null draw. -/
theorem exists_list_le_sum_exp {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (J : Finset β) (hit : β → Finset α) (w : β → ℝ)
    (u : α → ℝ) (hw : ∀ j ∈ J, 0 ≤ w j) (htotal : ∑ j ∈ J, w j ≤ 1)
    (hprob : ∀ p ∈ A, u p ≤ ∑ j ∈ J, if p ∈ hit j then w j else 0)
    (k : ℕ) :
    ∃ H : Finset β, H ⊆ J ∧ H.card ≤ k ∧
      ((A \ H.biUnion hit).card : ℝ) ≤ ∑ p ∈ A, exp (-(k:ℝ)*u p) := by
  classical
  induction k generalizing A with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ k ih =>
    let f (p : α) := exp (-(k:ℝ)*u p)
    let loss (j : β) := ∑ p ∈ A \ hit j, f p
    let target := ∑ p ∈ A, exp (-((k+1:ℕ):ℝ)*u p)
    by_cases trivial : ∑ p ∈ A, f p ≤ target
    · obtain ⟨H,hJ,hk,hh⟩ := ih A hprob
      exact ⟨H,hJ,hk.trans k.le_succ,hh.trans trivial⟩
    have hs : (∑ p ∈ A, f p) - target ≤
        ∑ j ∈ J, w j * ((∑ p ∈ A, f p) - loss j) := by
      have hsplit (j : β) : w j * ((∑ p ∈ A, f p) - loss j) =
          ∑ p ∈ A, (if p ∈ hit j then w j else 0) * f p := by
        have hd : A \ hit j = A.filter (fun p => p ∉ hit j) := by ext; simp
        simp only [loss, hd, sum_filter, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        by_cases hp : p ∈ hit j <;> simp [hp]
      simp_rw [hsplit]
      rw [sum_comm]
      unfold target
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro p hp
      rw [← sum_mul]
      have hh := mul_le_mul_of_nonneg_right (hprob p hp) (show 0 ≤ f p from (exp_pos _).le)
      have he : exp (-((k+1:ℕ):ℝ)*u p) = exp (-u p) * f p := by
        unfold f
        rw [← exp_add]
        congr 1
        push_cast
        ring
      rw [he]
      have hb := mul_le_mul_of_nonneg_right (add_one_le_exp (-u p))
        (show 0 ≤ f p from (exp_pos _).le)
      exact le_trans (by linarith only [hb]) hh
    have hn : J.Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hs
      exact trivial (sub_nonpos.mp hs)
    obtain ⟨j,hj,hmin⟩ := exists_min_image J loss hn
    have hjle : loss j ≤ target := by
      have hnn : 0 ≤ (∑ p ∈ A, f p) - loss j := sub_nonneg.mpr
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => (exp_pos _).le))
      have hh : (∑ p ∈ A, f p) - target ≤ (∑ p ∈ A, f p) - loss j := calc
        _ ≤ _ := hs
        _ ≤ ∑ i ∈ J, w i * ((∑ p ∈ A, f p) - loss j) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (sub_le_sub_left (hmin i hi) _) (hw i hi)
        _ = (∑ i ∈ J, w i) * ((∑ p ∈ A, f p) - loss j) := by rw [sum_mul]
        _ ≤ _ := mul_le_of_le_one_left hnn htotal
      linarith
    obtain ⟨H,hH,hk,hmiss⟩ := ih (A \ hit j) (fun p hp => hprob p (mem_sdiff.mp hp).1)
    refine ⟨insert j H, insert_subset hj hH, (card_insert_le _ _).trans (Nat.succ_le_succ hk), ?_⟩
    have heq : A \ (insert j H).biUnion hit = (A \ hit j) \ H.biUnion hit := by
      ext p
      simp only [biUnion_insert, mem_sdiff, mem_union]
      tauto
    rw [heq]
    exact hmiss.trans hjle

end PrimeShifts
