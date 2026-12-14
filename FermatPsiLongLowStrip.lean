module
public import FermatPsiCommonHeight
public import FermatPsiDeficitTransfer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Common truncation and the low-zero part of the long-window deficit -/

namespace FermatRank

open Filter Finset MeasureTheory
open scoped Classical ENNReal Topology

/-- The common-height choice for the variable length in (3.5). -/
noncomputable def fermatPsiLongHeight (X Y : ℝ) : ℝ := X/Y*(Real.log X)^4

/-- The admissible length range keeps the height in the range of the
real explicit formula. The logarithmic loss fits in any fixed upper
height-power tolerance. -/
theorem eventually_fermatPsiLongHeight_bounds {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/12)
    (R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X^(1/2 : ℝ) ≤ Y → Y ≤ X^(3/5 : ℝ) →
      let T := fermatPsiLongHeight X Y
      0 < Y ∧ max 2 R ≤ T ∧ T+3 ≤ X ∧ T^3 ≤ X^2 ∧
        T ≤ X^(1/2+u) ∧ (Real.log X)^4 ≤ X^u := by
  have hLog := (isLittleO_log_rpow_atTop (show 0 < u/4 by positivity)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hLog,eventually_ge_atTop (10 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_rpow_atTop (show (0 : ℝ) < 2/5 by norm_num)).eventually (eventually_ge_atTop (max 2 R)),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).eventually (eventually_ge_atTop (2 : ℝ))]
    with X hLsub hX hL hpow hpow' Y hYlo hYhi
  let T := fermatPsiLongHeight X Y
  have hX₀ : 0 < X := by linarith
  have hX₁ : 1 ≤ X := by linarith
  have hY₀ : 0 < Y := (Real.rpow_pos_of_pos hX₀ _).trans_le hYlo
  have hlog : Real.log X ≤ X^(u/4) := by
    simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hX₁),
      abs_of_nonneg (Real.rpow_nonneg hX₀.le _)] using hLsub
  have hlog₄ : (Real.log X)^4 ≤ X^u := by
    refine (pow_le_pow_left₀ (Real.log_nonneg hX₁) hlog 4).trans_eq ?_
    rw [← Real.rpow_natCast _ 4,← Real.rpow_mul hX₀.le]
    congr 1
    norm_num
  have hLo : X^(2/5 : ℝ) ≤ X/Y := by
    apply (le_div_iff₀ hY₀).mpr
    calc
      _ ≤ X^(2/5 : ℝ)*X^(3/5 : ℝ) :=
        mul_le_mul_of_nonneg_left hYhi (Real.rpow_nonneg hX₀.le _)
      _ = _ := by rw [← Real.rpow_add hX₀]; norm_num
  have hHi : X/Y ≤ X^(1/2 : ℝ) := by
    apply (div_le_iff₀ hY₀).mpr
    calc
      X = X^(1/2 : ℝ)*X^(1/2 : ℝ) := by rw [← Real.rpow_add hX₀]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hYlo (Real.rpow_nonneg hX₀.le _)
  have hTlo : max 2 R ≤ T := hpow.trans (hLo.trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)))
  have hThi : T ≤ X^(1/2+u) := by
    rw [Real.rpow_add hX₀]
    exact mul_le_mul hHi hlog₄ (pow_nonneg (Real.log_nonneg hX₁) _) (Real.rpow_nonneg hX₀.le _)
  have hTlim : T ≤ X^(2/3 : ℝ) := hThi.trans (Real.rpow_le_rpow_of_exponent_le hX₁ (by linarith))
  have hXmul : X^(2/3 : ℝ)*X^(1/3 : ℝ) = X := by rw [← Real.rpow_add hX₀]; norm_num
  have hTtwice : 2*T ≤ X := by
    calc
      _ ≤ 2*X^(2/3 : ℝ) := by linarith only [hTlim]
      _ ≤ X^(2/3 : ℝ)*X^(1/3 : ℝ) := by
        simpa only [mul_comm (2 : ℝ)] using
          mul_le_mul_of_nonneg_left hpow' (Real.rpow_nonneg hX₀.le (2/3))
      _ = _ := hXmul
  have hT₀ : 0 ≤ T := (zero_le_two.trans (le_max_left 2 R)).trans hTlo
  refine ⟨hY₀,hTlo,by linarith only [hTtwice,hX],?_,hThi,hlog₄⟩
  refine (pow_le_pow_left₀ hT₀ hTlim 3).trans_eq ?_
  rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hX₀.le]
  norm_num

/-- The unconditional low-second-moment contribution at the longer
heights has measure `O(X^ε X/Y)`, at the actual deficit scale. -/
theorem eventually_fermatPsiLongLowExceptional_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ,
      X^(1/2 : ℝ) ≤ Y → Y ≤ X^(3/5 : ℝ) →
      volume (fermatPsiStripExceptional X (Y/128)
        (fermatPsiZeroSum (fermatPsiLowZeros (fermatPsiLongHeight X Y)) (Y/(16*X)))) ≤
        ENNReal.ofReal (C*X^ε*(X/Y)) := by
  let u := min (ε/2) (1/12 : ℝ)
  have hu : 0 < u := lt_min (by positivity : 0 < ε/2) (by norm_num)
  obtain ⟨A,hA,hM⟩ := exists_fermatPsiLowSecondMoment_le_pairCount
  obtain ⟨B,hB,hE⟩ := eventually_fermatPsiLowPairCount_le_rpow (δ := u) hu
  obtain ⟨R,hR⟩ := eventually_atTop.mp hE
  refine ⟨64*A*B,by positivity,?_⟩
  filter_upwards [eventually_fermatPsiLongHeight_bounds hu (min_le_right _ _) R,
    eventually_ge_atTop (1 : ℝ)] with X hH hX Y hYlo hYhi
  let T := fermatPsiLongHeight X Y
  let d := Y/(16*X)
  obtain ⟨hY,hT,hTx,_,_,hLog⟩ := hH Y hYlo hYhi
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hRT : R ≤ T := (le_max_right 2 R).trans hT
  have hTu : T^u ≤ X^u := by
    have hT₀ : 0 ≤ T := (zero_le_two.trans (le_max_left 2 R)).trans hT
    exact Real.rpow_le_rpow hT₀ (by linarith only [hTx]) hu.le
  have hp : X^u*X^u ≤ X^ε := by
    rw [← Real.rpow_add hX₀]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [min_le_left (ε/2) (1/12 : ℝ)])
  have hTpos : 0 < T := (zero_lt_two.trans_le (le_max_left 2 R)).trans_le hT
  have hTp : T^(1+u) ≤ X^ε*(X/Y) := by
    rw [Real.rpow_add hTpos,Real.rpow_one]
    calc
      _ ≤ T*X^u := mul_le_mul_of_nonneg_left hTu hTpos.le
      _ = (X/Y)*((Real.log X)^4*X^u) := by dsimp [T,fermatPsiLongHeight]; ring
      _ ≤ (X/Y)*X^ε := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hLog (Real.rpow_nonneg hX₀.le _)).trans hp)
        (div_nonneg hX₀.le hY.le)
      _ = _ := mul_comm _ _
  have H : fermatPsiNormMoment X 2 (fermatPsiZeroSum (fermatPsiLowZeros T) d) ≤
      ENNReal.ofReal (A*B*d^2*X^2*T^(1+u)) :=
    (hM T d X hX hd).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (hR T hRT) (by positivity : 0 ≤ A*d^2*X^2)).trans_eq (by ring)))
  refine (fermatPsiStripExceptional_measure_le (by positivity : 0 < Y/128)
    (continuous_fermatPsiZeroSum (filter_subset _ _) d) H).trans (ENNReal.ofReal_le_ofReal ?_)
  have he : (A*B*d^2*X^2*T^(1+u))/(Y/128)^2 = 64*A*B*T^(1+u) := by
    dsimp [d]
    field_simp
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hTp (by positivity : 0 ≤ 64*A*B)).trans_eq (by ring)

/-- The low-strip `X/Y` saving fits the exact endpoint deficit
normalization uniformly up to `Y = X^(3/5)`. -/
theorem fermatPsiLongLowSaving_le_endpoint {X Y : ℝ} (hX : 1 ≤ X)
    (hY : 0 < Y) (hY' : Y ≤ X^(3/5 : ℝ)) :
    X/Y ≤ X^fermatShortPsiExponent *
      (Real.sqrt X/Y)^(2*fermatEndpointMomentOrder-1) := by
  let f := 2*fermatEndpointMomentOrder-1
  have hf : 1 ≤ f := by norm_num [f,fermatEndpointMomentOrder]
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hpow : Y^(f-1) ≤ X^((3/5)*(f-1)) := by
    exact (Real.rpow_le_rpow hY.le hY' (sub_nonneg.mpr hf)).trans_eq
      (Real.rpow_mul hX₀.le _ _).symm
  have hExp : 1+(3/5)*(f-1) ≤ fermatShortPsiExponent+(1/2)*f := by
    norm_num [f,fermatShortPsiExponent,fermatEndpointMomentOrder]
  have h0 : X*Y^(f-1) ≤ X^fermatShortPsiExponent*(X^(1/2 : ℝ))^f := by
    calc
      _ ≤ X*X^((3/5)*(f-1)) := mul_le_mul_of_nonneg_left hpow hX₀.le
      _ = X^(1+(3/5)*(f-1)) := by rw [Real.rpow_add hX₀,Real.rpow_one]
      _ ≤ X^(fermatShortPsiExponent+(1/2)*f) := Real.rpow_le_rpow_of_exponent_le hX hExp
      _ = _ := by rw [Real.rpow_add hX₀,Real.rpow_mul hX₀.le]
  rw [Real.sqrt_eq_rpow,Real.div_rpow (Real.rpow_nonneg hX₀.le _) hY.le,← mul_div_assoc]
  change X/Y ≤ X^fermatShortPsiExponent*(X^(1/2 : ℝ))^f/Y^f
  apply (div_le_div_iff₀ hY (Real.rpow_pos_of_pos hY _)).mpr
  have hEq : Y^f = Y^(f-1)*Y := by
    conv_lhs => rw [show f = f-1+1 by ring,Real.rpow_add hY,Real.rpow_one]
  rw [hEq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h0 hY.le

/-- The explicit-formula remainder at the variable height is
`o(Y)` uniformly in the same range, so a deficit forces the
full relative zero sum above `Y/64`. -/
theorem eventually_fermatPsiDeficit_subset_longZeroExceptional :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X^(1/2 : ℝ) ≤ Y → Y ≤ X^(3/5 : ℝ) →
      fermatPsiDeficitSet X Y ⊆ fermatPsiStripExceptional X (Y/64)
        (fermatPsiZeroSum (fermatZetaZeros (fermatPsiLongHeight X Y)) (Y/(16*X))) := by
  obtain ⟨A,hA,h⟩ := fermatPsi_uniform_common_height
  filter_upwards [eventually_fermatPsiLongHeight_bounds (u := (1/12 : ℝ))
    (by norm_num) (by norm_num) 2, eventually_ge_atTop (10 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (128*A)))]
    with X hH hX hL Y hYlo hYhi x hx
  let d := Y/(16*X)
  let T := fermatPsiLongHeight X Y
  obtain ⟨hY,hT,hTX,hT3,_,_⟩ := hH Y hYlo hYhi
  have hX₀ : 0 < X := by linarith
  have hL₁ : 1 ≤ Real.log X := (le_max_left 1 (128*A)).trans hL
  have hL₂ : 128*A ≤ (Real.log X)^2 := by
    have hL' := (le_max_right 1 (128*A)).trans hL
    have hsq := mul_le_mul_of_nonneg_right hL₁ (zero_le_one.trans hL₁)
    linarith
  have hT₂ : 2 ≤ T := (le_max_left _ _).trans hT
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hY_X : Y ≤ X := hYhi.trans (by
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
      (by norm_num : (3/5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one X))
  have hd₁ : d ≤ 1 := by
    dsimp [d]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hx₀ : 0 ≤ x := hX₀.le.trans hx.1.1
  have hx0 : x ∈ Set.Icc X (6*X) := ⟨hx.1.1,by linarith [hx.1.2]⟩
  have hx1 : (1+d)*x ∈ Set.Icc X (6*X) :=
    ⟨hx.1.1.trans (le_mul_of_one_le_left hx₀ (by linarith)), by
      have h := mul_le_mul (show 1+d ≤ 2 by linarith) hx.1.2 hx₀ (by norm_num : (0 : ℝ) ≤ 2)
      linarith⟩
  have hψ := abs_relativePsiError_le_zeroSum hd hx₀ (h X hX hL₁ T hT₂ hTX hT3 x hx0)
    (h X hX hL₁ T hT₂ hTX hT3 ((1+d)*x) hx1)
  have hMain : Y/32 ≤ d*x/2 := by
    have he : d*X/2 = Y/32 := by dsimp [d]; field_simp; norm_num
    rw [← he]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1.1 hd) (by norm_num)
  have hError : 2*(A*X*(Real.log X)^2/T) ≤ Y/64 := by
    have he : 2*(A*X*(Real.log X)^2/T) = 2*A*Y/(Real.log X)^2 := by
      dsimp [T,fermatPsiLongHeight]
      field_simp [hX₀.ne',hY.ne',show Real.log X ≠ 0 by linarith]
    rw [he]
    apply (div_le_iff₀ (by positivity : 0 < (Real.log X)^2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hL₂ hY.le]
  have hbad : d*x/2 < fermatRelativePsiError d x := by
    unfold fermatRelativePsiError
    have hx' : Chebyshev.psi ((1+d)*x)-Chebyshev.psi x < d*x/2 := hx.2
    exact lt_of_lt_of_le (by linarith only [hx']) (neg_le_abs _)
  exact ⟨hx.1,by linarith only [hbad,hMain,hψ,hError]⟩

/-- The residual threshold set from zeros on or to the right of the
critical line, at the actual long-window height. -/
def fermatPsiLongRightExceptional (X Y : ℝ) : Set ℝ :=
  let T := fermatPsiLongHeight X Y
  fermatPsiStripExceptional X (Y/128)
    (fermatPsiZeroSum ((fermatZetaZeros T).filter (fun ρ => 1/2 ≤ ρ.re)) (Y/(16*X)))

/-- The deficit measure is bounded by the exact manuscript scale for the
left-strip contribution plus the remaining right-strip exceptional
measure. The common-height explicit-formula remainder has been absorbed. -/
theorem eventually_fermatPsiDeficit_measure_le_right_add_endpoint {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ,
      X^(1/2 : ℝ) ≤ Y → Y ≤ X^(3/5 : ℝ) →
      volume (fermatPsiDeficitSet X Y) ≤
        volume (fermatPsiLongRightExceptional X Y) +
          ENNReal.ofReal (C * X^(fermatShortPsiExponent+ε) *
            (Real.sqrt X/Y)^(2*fermatEndpointMomentOrder-1)) := by
  obtain ⟨C,hC,hLow⟩ := eventually_fermatPsiLongLowExceptional_le hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hLow,eventually_fermatPsiDeficit_subset_longZeroExceptional,
    eventually_ge_atTop (1 : ℝ)] with X hL hF hX Y hYlo hYhi
  let T := fermatPsiLongHeight X Y
  let d := Y/(16*X)
  let s := fermatZetaZeros T
  let r := s.filter (fun ρ => 1/2 ≤ ρ.re)
  let low := fermatPsiStripExceptional X (Y/128) (fermatPsiZeroSum (fermatPsiLowZeros T) d)
  let right := fermatPsiLongRightExceptional X Y
  have hsplit (x : ℝ) : fermatPsiZeroSum s d x =
      fermatPsiZeroSum (fermatPsiLowZeros T) d x+fermatPsiZeroSum r d x := by
    unfold fermatPsiZeroSum fermatPsiLowZeros
    simpa only [not_lt,s,r] using (sum_filter_add_sum_filter_not s (fun ρ => ρ.re < 1/2)
      (fun ρ => fermatPsiZeroCoefficient d ρ*(x:ℂ)^ρ*(riemannZeta.order ρ : ℂ))).symm
  have hsub : fermatPsiDeficitSet X Y ⊆ right ∪ low := by
    intro x hx
    have hx' := hF Y hYlo hYhi hx
    change x ∈ Set.Icc X (3*X) ∧ Y/64 < ‖fermatPsiZeroSum s d x‖ at hx'
    by_cases hl : Y/128 < ‖fermatPsiZeroSum (fermatPsiLowZeros T) d x‖
    · exact Or.inr ⟨hx'.1,hl⟩
    · refine Or.inl ⟨hx'.1,?_⟩
      have hn := norm_add_le (fermatPsiZeroSum (fermatPsiLowZeros T) d x) (fermatPsiZeroSum r d x)
      change Y/128 < ‖fermatPsiZeroSum r d x‖
      rw [hsplit x] at hx'
      linarith only [hx'.2,hn,le_of_not_gt hl]
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hY : 0 < Y := (Real.rpow_pos_of_pos hX₀ _).trans_le hYlo
  have hLeft := fermatPsiLongLowSaving_le_endpoint hX hY hYhi
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right ?_ _))
  refine (hL Y hYlo hYhi).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left hLeft (by positivity : 0 ≤ C*X^ε)).trans_eq (by
    rw [Real.rpow_add hX₀]
    ring)

end FermatRank
