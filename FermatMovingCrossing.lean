module
public import FermatRank.BitCellCrossing
@[expose] public section
namespace FermatRank

/-- Exact rationalization of the moving-coefficient square-root difference. -/
theorem moving_sqrt_rationalization (y : ℝ) (hy : 0 ≤ y) :
    1 - Real.sqrt (1+2*y)/(1+y) =
      y^2 / ((1+y) * (1+y+Real.sqrt (1+2*y))) := by
  have hroot : 0 ≤ Real.sqrt (1+2*y) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (1+2*y))^2 = 1+2*y := Real.sq_sqrt (by linarith)
  have h1 : 0 < 1+y := by linarith
  have h2 : 0 < 1+y+Real.sqrt (1+2*y) := by linarith
  field_simp [ne_of_gt h1, ne_of_gt h2]
  nlinarith

/-- The actual paper crossing at αℓ=32dℓ/ℓ has the rationalized form;
this is exact and does not rely on an asymptotic expansion. -/
theorem moving_crossing_exact (ℓ : ℕ) (hℓ : 0 < ℓ) :
    let y := 32*dEll ℓ/(ℓ:ℝ)^2
    tEll ℓ (32*dEll ℓ/(ℓ:ℝ)) =
      (ℓ:ℝ)*y^2 / ((1+y)*(1+y+Real.sqrt (1+2*y))) := by
  let y : ℝ := 32*dEll ℓ/(ℓ:ℝ)^2
  have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hd : 0 ≤ dEll ℓ := le_trans (by norm_num) (dEll_bounds ℓ).1
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hrad : 1 + 64*dEll ℓ/(ℓ:ℝ)^2 = 1+2*y := by dsimp [y]; ring
  have halpha : (32*dEll ℓ/(ℓ:ℝ))/(ℓ:ℝ) = y := by dsimp [y]; ring
  change tEll ℓ (32*dEll ℓ/(ℓ:ℝ)) = _
  unfold tEll
  rw [hrad,halpha,moving_sqrt_rationalization y hy]
  ring

#print axioms moving_sqrt_rationalization
#print axioms moving_crossing_exact
end FermatRank
