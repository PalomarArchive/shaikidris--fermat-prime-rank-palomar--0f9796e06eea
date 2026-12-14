module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

/-!
# The two regimes of the signed-shift miss bound

The tangent estimate follows from the supporting line to the exponential
at zero and the nonnegativity of (1-a)(x-a)^2. It needs no differentiability
argument where the affine and exponential bounds meet.
-/

namespace PrimeShifts
open Finset Real

/-- Miss bound before the small correction for a forbidden zero shift. -/
noncomputable def signedMiss (a : ℝ) : ℝ :=
  if a ≤ 1 then exp (-a) else exp (-1) / a

/-- The coefficient in the signed-list part of the fixed-fraction theorem. -/
noncomputable def signedPhi (c : ℝ) : ℝ :=
  if c ≤ 1 - exp (-1) then -log (1-c) else exp (-1) / (1-c)

private theorem signed_exp_tangent {a z : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hz : 0 < z) :
    exp (-(a*z)) ≤ exp (-a) * (1 - a + a * (1/z)) := by
  let x := a*z
  have hx : 0 < x := mul_pos ha hz
  have hden : 0 < x-a+1 := by linarith
  have he : exp (-(x-a)) ≤ 1 / (x-a+1) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hden (add_one_le_exp (x-a))
  have ht : 1 / (x-a+1) ≤ 1-a+a*(1/z) := by
    rw [div_le_iff₀ hden]
    dsimp [x]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sq_nonneg (a*z-a)),
      mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ha1)) (sq_nonneg (z-1))]
  calc
    exp (-(a*z)) = exp (-a) * exp (-(x-a)) := by rw [← exp_add]; congr 1; dsimp [x]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (he.trans ht) (exp_pos _).le

private theorem signed_exp_ray {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    exp (-(a*z)) ≤ (exp (-1) / a) * (1 / z) := by
  have hm : a*z ≤ exp (a*z-1) := by linarith [add_one_le_exp (a*z-1)]
  have he : exp (-(a*z)) * (a*z) ≤ exp (-1) := by
    apply (mul_le_mul_of_nonneg_left hm (exp_pos (-(a*z))).le).trans_eq
    rw [← exp_add]
    congr 1
    ring
  rw [mul_one_div, le_div_iff₀ hz]
  exact (le_div_iff₀ ha).mpr (by linarith)

/-- The entire source average is controlled by the reciprocal first moment.
This permits arbitrary variation of the overlap masses with the sources. -/
theorem sum_signed_miss_le {α : Type*} (A : Finset α) (z : α → ℝ)
    (a : ℝ) (ha : 0 < a) (hz : ∀ p ∈ A, 0 < z p)
    (hmean : ∑ p ∈ A, 1 / z p ≤ A.card) :
    ∑ p ∈ A, exp (-(a*z p)) ≤ signedMiss a * A.card := by
  unfold signedMiss
  split_ifs with h
  · refine (sum_le_sum (s := A) (fun p hp => signed_exp_tangent ha h (hz p hp))).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hmean ha.le]
  · refine (sum_le_sum (s := A) (fun p hp => signed_exp_ray ha (hz p hp))).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hmean (by positivity)

/-- Strict slack in the budget gives strict slack in the miss probability,
including at the common endpoint of the two branches. -/
theorem signedPhi_budget_slack {a c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ha : signedPhi c < a) : 0 < a ∧ signedMiss a < 1-c := by
  have ht : 0 < 1 - c := by linarith
  have hl : log (1-c) < 0 := log_neg ht (by linarith)
  have he : 0 < exp (-1) := exp_pos _
  unfold signedPhi at ha
  unfold signedMiss
  by_cases h : c ≤ 1 - exp (-1)
  · rw [ite_eq_left h] at ha
    have ha0 : 0 < a := by linarith
    refine ⟨ha0, ?_⟩
    split_ifs with h'
    · exact (exp_lt_exp.mpr (show -a < log (1-c) by linarith)).trans_eq (exp_log ht)
    · exact (div_lt_iff₀ ha0).mpr
        (by linarith [mul_lt_mul_of_pos_left (lt_of_not_ge h') ht])
  · rw [ite_eq_right h] at ha
    have hm := (div_lt_iff₀ ht).mp ha
    have ha1 : 1 < a := by
      by_contra! ha1
      linarith [mul_le_mul_of_nonneg_right ha1 ht.le]
    rw [ite_eq_right (not_le.mpr ha1)]
    have ha0 : 0 < a := by linarith
    exact ⟨ha0, (div_lt_iff₀ ha0).mpr (by linarith)⟩

end PrimeShifts
