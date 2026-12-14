module
public import CompleteShiftMargin
@[expose] public section

/-!
# The signed radius and the rounded complete-cover budget
-/

namespace PrimeShifts
open Real Filter

/-- The selected multiplier satisfies both radius bounds. -/
theorem complete_radius_bounds (X : ℝ) (w : ℕ) (hX : 2 < X) (hL : 1 < log X)
    (hw : LargestCoverPrimorial X w) :
    X ≤ ((completeMultiplier X*w:ℕ):ℝ)^2 ∧
    2*log (4*((completeMultiplier X*w:ℕ)+1:ℝ)) ≤
      log X + 2*log 16 + 4 * log (log X) + 2 * log X / log (log X) := by
  let m := completeMultiplier X
  let R : ℝ := (m*w:ℕ)
  have hx : 0 < X := by linarith
  have hl : 0 < log X := by linarith
  have ha := log_pos hL
  have hs : 1 ≤ √X := one_le_sqrt.mpr (by linarith)
  have hwp : 0 < w := by obtain ⟨n,h⟩ := hw.1; rw [h]; exact primorial_pos _
  have hw1 : (1:ℝ) ≤ w := by exact_mod_cast hwp
  have hm : √X ≤ √X * (log X)^2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL.le)
  have hml : √X * (log X)^2 ≤ m := Nat.le_ceil _
  have hmu : (m:ℝ) ≤ 2 * (√X * (log X)^2) := by
    have h : (m:ℝ) < √X * (log X)^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hr : √X ≤ R := by
    unfold R
    rw [Nat.cast_mul]
    exact (hm.trans hml).trans (le_mul_of_one_le_right (by positivity) hw1)
  refine ⟨by simpa only [sq_sqrt hx.le] using pow_le_pow_left₀ (sqrt_nonneg X) hr 2, ?_⟩
  have hu : R ≤ 2 * (√X * (log X)^2) * exp (log X / log (log X)) := by
    unfold R
    rw [Nat.cast_mul]
    exact mul_le_mul hmu hw.2.1 (by positivity) (by positivity)
  have hlog := log_le_log (by positivity : 0 < 4*(R+1))
    (show 4*(R+1) ≤ 16 * (√X * (log X)^2) * exp (log X / log (log X)) by linarith)
  conv_rhs at hlog =>
    rw [log_mul (by positivity) (by positivity), log_exp, log_mul (by norm_num) (by positivity),
      log_mul (by positivity) (by positivity), log_sqrt hx.le, log_pow]
  push_cast at hlog
  change 2 * log (4*(R+1)) ≤ _
  rw [mul_div_assoc]
  linarith only [hlog]

end PrimeShifts
