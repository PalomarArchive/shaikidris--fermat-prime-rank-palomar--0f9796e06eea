module
public import FermatMovingCrossing
@[expose] public section
namespace FermatRank

/-- Uniform cubic remainder in the rationalized square-root expression. -/
theorem moving_rationalized_cubic_remainder (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    |y^2 / ((1+y)*(1+y+Real.sqrt (1+2*y))) - y^2/2| ≤ 2*y^3 := by
  let D : ℝ := (1+y)*(1+y+Real.sqrt (1+2*y))
  have hs0 : 0 ≤ Real.sqrt (1+2*y) := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt (1+2*y) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+2*y by linarith)
  have hsupper : Real.sqrt (1+2*y) ≤ 1+y := by
    rw [← Real.sqrt_sq (show 0 ≤ 1+y by linarith)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hDlo : 2 ≤ D := by dsimp [D]; nlinarith
  have hDhi : D ≤ 2+6*y := by dsimp [D]; nlinarith [mul_nonneg (show 0 ≤ 1+y by linarith) (sub_nonneg.mpr hsupper)]
  have hDpos : 0 < D := by linarith
  have hrecip0 : 0 ≤ (1/2:ℝ) - 1/D := by
    have hh : 1/D ≤ (1/2:ℝ) := (div_le_iff₀ hDpos).2 (by linarith)
    linarith
  have hrecip : (1/2:ℝ) - 1/D ≤ 2*y := by
    have hh : (1/2:ℝ) - 2*y ≤ 1/D := by
      apply (le_div_iff₀ hDpos).2
      nlinarith [mul_nonneg hy (sub_nonneg.mpr hDlo)]
    linarith
  have hq : 0 ≤ y^2 := sq_nonneg y
  have hbound := mul_le_mul_of_nonneg_left hrecip hq
  have hnon := mul_nonneg hq hrecip0
  change |y^2 / D - y^2/2| ≤ 2*y^3
  have hid : y^2 / D - y^2/2 = -(y^2 * ((1/2:ℝ) - 1/D)) := by ring
  rw [hid, abs_neg, abs_of_nonneg hnon]
  nlinarith [hbound]

/-- The moving threshold has the paper's ℓ⁻³ leading term, with an
explicit uniform ℓ⁻⁵ remainder for ℓ≥16. -/
theorem moving_crossing_explicit_error (ℓ : ℕ) (hℓ : 16 ≤ ℓ) :
    |tEll ℓ (32*dEll ℓ/(ℓ:ℝ)) - 512*(dEll ℓ)^2/(ℓ:ℝ)^3| ≤
      524288/(ℓ:ℝ)^5 := by
  have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hℓ16 : (16:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hd0 : 0 ≤ dEll ℓ := le_trans (by norm_num) (dEll_bounds ℓ).1
  have hd2 : dEll ℓ ≤ 2 := (dEll_bounds ℓ).2.le
  let y : ℝ := 32*dEll ℓ/(ℓ:ℝ)^2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hybound : y ≤ 64/(ℓ:ℝ)^2 := by
    dsimp [y]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  have hy1 : y ≤ 1 := by
    have hh : (64:ℝ) ≤ (ℓ:ℝ)^2 := by nlinarith
    have hh' : 64/(ℓ:ℝ)^2 ≤ 1 := (div_le_one₀ (sq_pos_of_pos hℓpos)).2 hh
    exact hybound.trans hh'
  have hrem := moving_rationalized_cubic_remainder y hy hy1
  have hscale := mul_le_mul_of_nonneg_left hrem hℓpos.le
  have hmain : (ℓ:ℝ) * y^2 / 2 = 512*(dEll ℓ)^2/(ℓ:ℝ)^3 := by
    dsimp [y]
    field_simp [ne_of_gt hℓpos]
    ring
  have hidentity : tEll ℓ (32*dEll ℓ/(ℓ:ℝ)) - 512*(dEll ℓ)^2/(ℓ:ℝ)^3 =
      (ℓ:ℝ) * (y^2 / ((1+y)*(1+y+Real.sqrt (1+2*y))) - y^2/2) := by
    rw [moving_crossing_exact ℓ (by omega), ← hmain]
    ring
  have hcube := pow_le_pow_left₀ hy hybound 3
  have hcube' := mul_le_mul_of_nonneg_left hcube (show 0 ≤ 2*(ℓ:ℝ) by positivity)
  have hcost : 2*(ℓ:ℝ)*(64/(ℓ:ℝ)^2)^3 = 524288/(ℓ:ℝ)^5 := by
    field_simp [ne_of_gt hℓpos]
    ring
  rw [hidentity, abs_mul, abs_of_pos hℓpos]
  rw [← hcost]
  nlinarith

#print axioms moving_crossing_explicit_error
#print axioms moving_rationalized_cubic_remainder
end FermatRank
