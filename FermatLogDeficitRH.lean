module
public import FermatLogSecondMomentRH
public import FermatSqrtDeficitRH

@[expose] public section

/-! # Logarithmic control of the long-window deficits under RH -/

namespace FermatRank
open Filter Finset MeasureTheory
open scoped ENNReal

/-- The mean square over the full zero set gives precisely two logarithms
in the exceptional measure. -/
theorem eventually_fermatPsiDeficit_log_rh (h : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ,
      X^(1/2 : ℝ) ≤ Y → Y ≤ X^(3/5 : ℝ) →
      volume (fermatPsiDeficitSet X Y) ≤ ENNReal.ofReal (C*(Real.log X)^2*(X/Y)) := by
  obtain ⟨A,hA,hM⟩ := exists_fermatPsiSecondMoment_log_rh h
  refine ⟨1024*A,by positivity,?_⟩
  filter_upwards [eventually_fermatPsiLongHeight_bounds (u := 1/12)
    (by norm_num) le_rfl 2,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_fermatPsiDeficit_subset_longZeroExceptional]
    with X hH hX hL hs Y hlo hhi
  let T := fermatPsiLongHeight X Y
  let d := Y/(16*X)
  have hx : 0 < X := zero_lt_one.trans_le hX
  obtain ⟨hY,hT₂,hT₃,_,_,_⟩ := hH Y hlo hhi
  have hT : 1 ≤ T := (by norm_num : (1:ℝ) ≤ max 2 2).trans hT₂
  have hYX : Y ≤ X := hhi.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (3/5:ℝ) ≤ 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ 1 := by
    dsimp [d]; apply (div_le_iff₀ (by positivity : 0 < 16*X)).mpr; linarith
  have hl : Real.log (T+3)+1 ≤ 2*Real.log X := by
    have hh := Real.log_le_log (by linarith : 0 < T+3) hT₃
    linarith
  have hn : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
  refine (measure_mono (hs Y hlo hhi)).trans ?_
  refine (fermatPsiStripExceptional_measure_le (by positivity : 0 < Y/64)
    (continuous_fermatPsiZeroSum (Subset.rfl : fermatZetaZeros T ⊆ fermatZetaZeros T) d)
    (hM T d X hT hX hd hd')).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (A*d*X^2*(2*Real.log X)^2)/(Y/64)^2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
          (by positivity)) (by positivity)
    _ = _ := by dsimp [d]; field_simp; ring

/-- Integer form of the long-window bound, preserving the dependence on Y. -/
theorem eventually_fermatDeficit_card_log_rh (h : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℕ,
      X^(1/2 : ℝ) ≤ (Y : ℝ) → (Y : ℝ) ≤ X^(3/5 : ℝ) →
      ((fermatDeficitStarts X Y).card : ℝ) ≤ C*(Real.log X)^2*(X/Y) := by
  obtain ⟨C,hC,h⟩ := eventually_fermatPsiDeficit_log_rh h
  refine ⟨C+1, by linarith, ?_⟩
  filter_upwards [h,eventually_sqrt_deficit_unit_interval_subset,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with X hX hunit hX2 hL Y hY hY'
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hY0 : 0 < (Y : ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hY
  have hvol := (card_erase_deficits_le_volume (hunit Y hY hY')).trans (hX Y hY hY')
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr
  have hYX : (Y:ℝ) ≤ X := hY'.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3/5:ℝ) ≤ 1))
  let bad := fermatDeficitStarts X Y
  let b := ⌊X⌋₊+1
  have hcount : (bad.card : ℝ) ≤ ((bad.erase b).card : ℝ) + 1 := by
    have ht := pred_card_le_card_erase (s := bad) (a := b)
    exact_mod_cast (show bad.card ≤ (bad.erase b).card + 1 by omega)
  have hA : 1 ≤ (Real.log X)^2*(X/Y) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) ((one_le_div hY0).mpr hYX)
  exact hcount.trans ((add_le_add hr hA).trans_eq (by ring))

end FermatRank
