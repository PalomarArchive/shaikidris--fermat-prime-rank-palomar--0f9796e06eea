module
public import FermatContinuousExceptions
@[expose] public section
namespace FermatRank

/-- The stretched exponential decays slowly enough that `X E^3 ≥ 1`
once `log X ≥ 256`. -/
theorem stretched_cube_lower (X : ℝ) (hX : Real.exp 256 ≤ X) :
    1 ≤ X * (Real.exp (-((Real.log X)^((1:ℝ)/4))))^3 := by
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hL : (256:ℝ) ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 256) hX
    simpa only [Real.log_exp] using h
  have hL0 : 0 ≤ Real.log X := by linarith
  have hpow : (Real.log X)^((1:ℝ)/4) ≤ Real.sqrt (Real.log X) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsqrt := Real.sq_sqrt hL0
  have hsqnn : 0 ≤ Real.sqrt (Real.log X) := Real.sqrt_nonneg _
  have hLsq : 0 ≤ (Real.log X)*(Real.log X-16) := mul_nonneg hL0 (by linarith)
  have hs : 4*Real.sqrt (Real.log X) ≤ Real.log X := by nlinarith
  have h3 : 3*(Real.log X)^((1:ℝ)/4) ≤ Real.log X := by linarith
  have he : Real.exp (-(Real.log X)) ≤
      (Real.exp (-((Real.log X)^((1:ℝ)/4))))^3 := by
    calc
      _ ≤ Real.exp (-((Real.log X)^((1:ℝ)/4)) + -((Real.log X)^((1:ℝ)/4)) + -((Real.log X)^((1:ℝ)/4))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  have hm := mul_le_mul_of_nonneg_left he hXpos.le
  simpa [Real.exp_neg, Real.exp_log hXpos, ne_of_gt hXpos] using hm

#print axioms stretched_cube_lower
end FermatRank
