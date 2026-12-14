module
public import FermatRatioRelative
@[expose] public section
namespace FermatRank
open Filter Real
open scoped Topology

/-- A quadratic remainder for 1−exp(−t), valid for all t≥0. -/
theorem one_sub_exp_neg_quadratic (t : ℝ) (ht : 0 ≤ t) :
    |(1 - Real.exp (-t)) - t| ≤ t^2 := by
  have hepos : 0 < Real.exp (-t) := Real.exp_pos _
  have hele : Real.exp (-t) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (show -t ≤ 0 by linarith)
  have helower : 1-t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hprod : (1+t) * Real.exp (-t) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) hepos.le
    have heq : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hlow : t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by nlinarith
  have hupper : 1 - Real.exp (-t) ≤ t := by linarith
  have hrem : t - (1 - Real.exp (-t)) ≤ t^2 := by
    have hh := mul_le_mul_of_nonneg_left helower ht
    nlinarith
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- The limiting bit-cell profile has its linear Taylor term with a
uniform quadratic error on the nonnegative half-line. -/
theorem phiCell_linear_quadratic (v : ℝ) (hv : 0 ≤ v) :
    |phiCell v - ((Real.log 2)/2 / (1-(2:ℝ)^(-(1:ℝ)/2))) * v| ≤ v^2 := by
  let b : ℝ := Real.log 2/2
  let D : ℝ := 1-(2:ℝ)^(-(1:ℝ)/2)
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hbhalf : b ≤ 1/2 := by
    dsimp [b]
    have hlog : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      linarith
    linarith
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hD : (1/4:ℝ) ≤ D := by
    dsimp [D]
    rw [show (2:ℝ)^(-(1:ℝ)/2) = (Real.sqrt 2)⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]; ring_nf]
    have hsq : (1.4:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hi : (Real.sqrt 2)⁻¹ ≤ 3/4 := by
      rw [inv_le_comm₀ hsqrt (by norm_num)]; linarith
    linarith
  have hDpos : 0 < D := by linarith
  have hrpow : (2:ℝ)^(-v/2) = Real.exp (-(b*v)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    congr 1
    dsimp [b]; ring
  have hq := one_sub_exp_neg_quadratic (b*v) (mul_nonneg hb0 hv)
  have hq' : |(1-Real.exp (-(b*v))) - b*v| / D ≤ (b*v)^2 / D :=
    div_le_div_of_nonneg_right hq hDpos.le
  have hsmall : (b*v)^2 / D ≤ v^2 := by
    apply (div_le_iff₀ hDpos).2
    have hb2 : b^2 ≤ (1/4:ℝ) := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hb2 (sq_nonneg v)
    have hh' := mul_le_mul_of_nonneg_right hD (sq_nonneg v)
    nlinarith
  calc
    _ = |(1-Real.exp (-(b*v))) - b*v| / D := by
      unfold phiCell
      rw [hrpow]
      change |(1-Real.exp (-(b*v)))/D - (b/D)*v| = _
      have heq : (1-Real.exp (-(b*v)))/D - (b/D)*v =
          ((1-Real.exp (-(b*v))) - b*v)/D := by ring
      rw [heq, abs_div, abs_of_pos hDpos]
    _ ≤ (b*v)^2 / D := hq'
    _ ≤ v^2 := hsmall

#print axioms one_sub_exp_neg_quadratic
#print axioms phiCell_linear_quadratic
end FermatRank
