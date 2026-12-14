module
public import FermatFiniteTail
public import FermatRank.CohortPrimeMass
@[expose] public section

/-!
# Quantitative prime-count normalization on a real dyadic block

A uniform bound for the count in every initial segment of `(X,2X]` supplies
the discrepancy for weighted summation over the starting primes.
-/

namespace FermatRank

open Filter Asymptotics

/-- The discrepancy of the actual prime count on `(X,Y]` from its constant
density approximation is `O(X/(log X)^2)`, uniformly for `X ≤ Y ≤ 2X`. -/
theorem eventually_primeCounting_dyadic_discrepancy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ≤ Y → Y ≤ 2 * X →
      |((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) - (Y - X) / Real.log X| ≤
        C * (X / Real.log X ^ 2) := by
  obtain ⟨C, hC⟩ := (primeCounting_sub_logIntegral_isBigO_div_log_pow 2).bound
  obtain ⟨L, hL⟩ := eventually_atTop.mp hC
  let D := max C 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨3 * D + Real.log 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max L (3 : ℝ))] with X hX Y hXY hY
  have hXL : L ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hx : 0 < X := by linarith
  have hy : 0 < Y := hx.trans_le hXY
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogXY : Real.log X ≤ Real.log Y := Real.log_le_log hx hXY
  have hlogY : 0 < Real.log Y := hlogX.trans_le hlogXY
  have hlogdiff : Real.log Y - Real.log X ≤ Real.log 2 := by
    have h := Real.log_le_log hy hY
    rw [Real.log_mul (by norm_num) hx.ne'] at h
    linarith
  have hEndpoint (u : ℝ) (hu : X ≤ u) :
      |(Nat.primeCounting ⌊u⌋₊ : ℝ) - logIntegral u| ≤ D * (u / Real.log u ^ 2) := by
    have hu0 : 0 < u := hx.trans_le hu
    have hlogu : 0 < Real.log u := hlogX.trans_le (Real.log_le_log hx hu)
    have hb := hL u (hXL.trans hu)
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ u / Real.log u ^ 2 by positivity)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hYratio : Y / Real.log Y ^ 2 ≤ 2 * (X / Real.log X ^ 2) := calc
    _ ≤ Y / Real.log X ^ 2 := div_le_div_of_nonneg_left hy.le (by positivity)
      (pow_le_pow_left₀ hlogX.le hlogXY 2)
    _ ≤ (2 * X) / Real.log X ^ 2 := div_le_div_of_nonneg_right hY (by positivity)
    _ = _ := by ring
  have habs : |((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
      (logIntegral Y - logIntegral X)| ≤ 3 * D * (X / Real.log X ^ 2) := by
    have heq : ((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
        (logIntegral Y - logIntegral X) = ((Nat.primeCounting ⌊Y⌋₊ : ℝ) - logIntegral Y) -
          ((Nat.primeCounting ⌊X⌋₊ : ℝ) - logIntegral X) := by ring
    rw [heq]
    calc
      _ ≤ |(Nat.primeCounting ⌊Y⌋₊ : ℝ) - logIntegral Y| +
          |(Nat.primeCounting ⌊X⌋₊ : ℝ) - logIntegral X| := abs_sub _ _
      _ ≤ D * (2 * (X / Real.log X ^ 2)) + D * (X / Real.log X ^ 2) :=
        add_le_add ((hEndpoint Y hXY).trans (mul_le_mul_of_nonneg_left hYratio hD.le))
          (hEndpoint X le_rfl)
      _ = _ := by ring
  obtain ⟨hliLower, hliUpper⟩ := logIntegral_sub_bounds (by linarith : 2 ≤ X) hXY
  have hli : |(logIntegral Y - logIntegral X) - (Y - X) / Real.log X| ≤
      Real.log 2 * (X / Real.log X ^ 2) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hliUpper), neg_sub]
    calc
      _ ≤ (Y - X) / Real.log X - (Y - X) / Real.log Y := sub_le_sub_left hliLower _
      _ = (Y - X) * (Real.log Y - Real.log X) / (Real.log X * Real.log Y) := by
        field_simp
      _ ≤ (X * Real.log 2) / (Real.log X * Real.log Y) := div_le_div_of_nonneg_right
        (mul_le_mul (by linarith) hlogdiff (by linarith) hx.le) (by positivity)
      _ ≤ (X * Real.log 2) / Real.log X ^ 2 := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hlogXY hlogX.le)
      _ = _ := by ring
  calc
    _ ≤ |((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
        (logIntegral Y - logIntegral X)| +
        |(logIntegral Y - logIntegral X) - (Y - X) / Real.log X| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [add_le_add habs hli]

/-- The precise dyadic start set has cardinality `X/log X` with additive
error `O(X/(log X)^2)`. -/
theorem eventually_primeStartIndices_card_discrepancy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |((primeStartIndices X).card : ℝ) - X / Real.log X| ≤ C * (X / Real.log X ^ 2) := by
  obtain ⟨C, hC, h⟩ := eventually_primeCounting_dyadic_discrepancy
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with X hX h
  have hXX : X ≤ 2 * X := by linarith
  unfold primeStartIndices
  rw [Nat.card_Ico, Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_mono hXX))]
  simpa only [two_mul, add_sub_cancel_right] using h (2 * X) hXX le_rfl

end FermatRank
