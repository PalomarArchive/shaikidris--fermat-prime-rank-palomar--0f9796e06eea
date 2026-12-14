module
public import FermatLogSecondMomentRH

@[expose] public section

/-! # Fixed-tolerance prime windows at the square root under RH -/

namespace FermatRank
open Filter Finset MeasureTheory
open scoped ENNReal

/-- Each fixed relative length up to eight times the square-root scale
has only square-root times log-squared many bad starts. -/
theorem eventually_sqrt_relativePsi_volume_rh (hrh : RiemannHypothesis)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ d : ℝ, 0 < d → d ≤ 1 → d*X ≤ 8*Real.sqrt X →
        volume (fermatRelativePsiBadReals X d (δ*Real.sqrt X/8)) ≤
          ENNReal.ofReal (C*Real.sqrt X*(Real.log X)^2) := by
  obtain ⟨A,hA,h⟩ := fermatPsi_uniform_common_height
  obtain ⟨B,hB,hM⟩ := exists_fermatPsiSecondMoment_log_rh hrh
  refine ⟨8192*B/δ^2,by positivity,?_⟩
  filter_upwards [eventually_fermatPsiLongHeight_bounds (u := 1/12) (by norm_num)
    le_rfl 2,eventually_ge_atTop (10:ℝ),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (max 1 (32*A/δ)))] with X hH hX hL d hd0 hd₁ hdx
  let Y := Real.sqrt X
  let T := fermatPsiLongHeight X Y
  have hX₀ : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hd := hd0.le
  have hYlo : X^(1/2:ℝ) ≤ Y := by dsimp [Y]; rw [Real.sqrt_eq_rpow]
  have hYhi : Y ≤ X^(3/5:ℝ) := by
    dsimp [Y]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  obtain ⟨hY,hT,hTX,hT3,_,_⟩ := hH Y hYlo hYhi
  have hT₂ : 2 ≤ T := (le_max_left _ _).trans hT
  have hL₁ : 1 ≤ Real.log X := (le_max_left _ _).trans hL
  have hL₂ : 32*A ≤ (Real.log X)^2*δ := by
    apply (div_le_iff₀ hδ).mp
    exact ((le_max_right _ _).trans hL).trans (by nlinarith only [hL₁])
  have hError : 2*(A*X*(Real.log X)^2/T) ≤ δ*Y/16 := by
    have he : 2*(A*X*(Real.log X)^2/T) = 2*A*Y/(Real.log X)^2 := by
      dsimp [T,fermatPsiLongHeight]
      field_simp [hX₀.ne',hY.ne',show Real.log X ≠ 0 by linarith]
    rw [he]
    apply (div_le_iff₀ (by positivity : 0 < (Real.log X)^2)).mpr
    linarith only [mul_le_mul_of_nonneg_right hL₂ hY.le]
  have hsub : fermatRelativePsiBadReals X d (δ*Y/8) ⊆
      fermatPsiStripExceptional X (δ*Y/16) (fermatPsiZeroSum (fermatZetaZeros T) d) := by
    intro x hx
    have hx₀ : 0 ≤ x := hX₀.le.trans hx.1.1
    have hx0 : x ∈ Set.Icc X (6*X) := ⟨hx.1.1,by linarith [hx.1.2]⟩
    have hx1 : (1+d)*x ∈ Set.Icc X (6*X) :=
      ⟨hx.1.1.trans (le_mul_of_one_le_left hx₀ (by linarith)), by
        have h := mul_le_mul (show 1+d ≤ 2 by linarith) hx.1.2 hx₀ (by norm_num : (0 : ℝ) ≤ 2)
        linarith⟩
    have hψ := abs_relativePsiError_le_zeroSum hd hx₀ (h X hX hL₁ T hT₂ hTX hT3 x hx0)
      (h X hX hL₁ T hT₂ hTX hT3 ((1+d)*x) hx1)
    exact ⟨hx.1,by linarith only [hx.2,hψ,hError]⟩
  have hn : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
  have hl : Real.log (T+3)+1 ≤ 2*Real.log X := by
    have hh := Real.log_le_log (by linarith : 0 < T+3) hTX
    linarith
  refine (measure_mono hsub).trans ((fermatPsiStripExceptional_measure_le
    (by positivity : 0 < δ*Y/16) (continuous_fermatPsiZeroSum
      (Subset.rfl : fermatZetaZeros T ⊆ fermatZetaZeros T) d)
    (hM T d X (by linarith) hx1 hd0 hd₁)).trans (ENNReal.ofReal_le_ofReal ?_))
  have hsq : Y^2 = X := Real.sq_sqrt hX₀.le
  calc
    _ ≤ B*d*X^2*(2*Real.log X)^2/(δ*Y/16)^2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
          (by positivity)) (by positivity)
    _ = (1024*B/δ^2)*(d*X)*(Real.log X)^2 := by
      rw [div_pow (δ*Y),mul_pow δ Y,hsq]
      field_simp
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdx (by positivity : 0 ≤ 1024*B/δ^2))
      (sq_nonneg (Real.log X))).trans_eq (by ring)

/-- Discretized version with tolerance δ √X / 4. -/
theorem eventually_sqrt_relativePsi_card_rh (h : RiemannHypothesis)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ d : ℝ, 0 < d → d ≤ 1 → d*X ≤ 8*Real.sqrt X →
        ((fermatRelativePsiBadIntegers X d (δ*Real.sqrt X/4)).card:ℝ) ≤
          C*Real.sqrt X*(Real.log X)^2 := by
  obtain ⟨C,hC,hv⟩ := eventually_sqrt_relativePsi_volume_rh h hδ
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hv,eventually_ge_atTop (8:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ)),eventually_log_le_mul_rpow
      (show (0:ℝ) < 1/2 by norm_num) (show 0 < δ/40 by positivity)]
    with X hvX hx hl hlog d hd hd' hdx
  have hx₁ : 1 ≤ X := by linarith
  have hp : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hx₁
  have hb : 2*Real.log (8*X)+1 ≤ δ*Real.sqrt X/8 := by
    have hu := Real.log_le_log (by positivity : 0 < 8*X) (show 8*X ≤ X^2 by nlinarith)
    rw [Real.log_pow,Nat.cast_ofNat] at hu
    rw [← Real.sqrt_eq_rpow] at hlog
    linarith only [hu,hlog,hl]
  rw [show δ*Real.sqrt X/4 = δ*Real.sqrt X/8+δ*Real.sqrt X/8 by ring]
  refine (card_relativePsiBadIntegers_le_of_measure hx₁ hd.le hd' (by positivity :
    0 ≤ C*Real.sqrt X*(Real.log X)^2) hb (hvX d hd hd' hdx)).trans ?_
  linarith only [one_le_mul_of_one_le_of_one_le hp (show 1 ≤ (Real.log X)^2 from one_le_pow₀ hl)]

end FermatRank
