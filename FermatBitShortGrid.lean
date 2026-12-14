module
public import FermatRestartAsymptotic
public import FermatGridExponentialDecay
public import FermatGridCorollary
public import FermatRank.MissLaw

@[expose] public section

/-! # The actual bit-cell grid from the simultaneous short-count bound -/

namespace FermatRank

open Filter Finset Real Asymptotics
open scoped Classical Topology


theorem tendsto_fermatBitScale_atTop : Tendsto fermatBitScale atTop atTop :=
  ((tendsto_rpow_atTop_of_base_gt_one (2:ℝ) (by norm_num)).comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))).comp tendsto_natCast_atTop_atTop

theorem log_fermatBitScale (ℓ : ℕ) : Real.log (fermatBitScale ℓ) = (ℓ:ℝ)/2*Real.log 2 := by
  unfold fermatBitScale
  rw [Real.log_rpow (by norm_num)]

/-- Every fixed polynomial of the bit length is eventually smaller than
any fixed positive power of the underlying bit scale. -/
theorem eventually_bitPolynomial_le_scale_rpow (K q : ℝ) (hK : 0 < K) (hq : 0 < q) (n : ℕ) :
    ∀ᶠ ℓ : ℕ in atTop, K*((ℓ:ℝ)+8)^n ≤ (fermatBitScale ℓ)^q := by
  let L := 18/Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  have hbig := (isLittleO_log_rpow_rpow_atTop (n:ℝ) hq).bound
    (inv_pos.mpr (show 0 < K*L^n by positivity))
  filter_upwards [tendsto_fermatBitScale_atTop.eventually hbig,
    eventually_ge_atTop (1:ℕ)] with ℓ hbigℓ hℓ
  let Y := fermatBitScale ℓ
  have hℓ' : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hYn : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hYlog : 0 < Real.log Y := by rw [log_fermatBitScale]; positivity
  have hbound : (Real.log Y)^n ≤ (K*L^n)⁻¹*Y^q := by
    change ‖Real.log Y ^ (n:ℝ)‖ ≤ (K*L^n)⁻¹ * ‖Y^q‖ at hbigℓ
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hYlog.le _),
      abs_of_nonneg (Real.rpow_nonneg hYn.le _)] using hbigℓ
  have hlogmul : L*Real.log Y = 9*(ℓ:ℝ) := by
    rw [log_fermatBitScale]
    dsimp [L]
    field_simp
    ring
  calc
    _ ≤ K*(L*Real.log Y)^n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hlogmul,hℓ']) _) hK.le
    _ = (K*L^n)*(Real.log Y)^n := by rw [mul_pow,mul_assoc]
    _ ≤ (K*L^n)*((K*L^n)⁻¹*Y^q) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ (by positivity : K*L^n ≠ 0),one_mul]

/-- The integer exceptional starts for the simultaneous short-count
estimate, including all real lengths in its prescribed range. -/
noncomputable def fermatBitShortBadStarts (A X : ℝ) : Finset ℕ :=
  (Icc ⌈X⌉₊ ⌊3*X⌋₊).filter fun p =>
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 10*Real.sqrt X*fermatPredictionCap (1/4) X*Real.log X ∧
      A*Real.sqrt X/((fermatPredictionCap (1/4) X)^4*Real.log X) < fermatShortCountError p y

private theorem primeWindowCount_eq_successor (p t : ℕ) :
    primeWindowCount p t = (primeSuccessorCount p t : ℝ) := by
  unfold primeWindowCount primeSuccessorCount
  rw [← Nat.cast_add,Nat.floor_natCast]

/-- Every length of the actual shifted reference grid is admissible for
(3.3). The same integer-start exceptional set handles every length. -/
theorem eventually_bitGridBound
    (A : ℝ) (hA : 0 < A) (D : ℕ) :
    ∀ᶠ ℓ : ℕ in atTop,
      let Y := fermatBitScale ℓ
      let X := Y/2
      let T := Real.sqrt Y/(Real.log Y)^D
      let step := ⌊T*Real.log (Y/Real.sqrt 2)/2⌋₊
      ∀ t ∈ shiftedLengthGrid
        (prefixCutoff ℓ ⌈Y/Real.sqrt 2⌉₊ - ⌈Y/Real.sqrt 2⌉₊)
        (prefixCutoff ℓ ⌈Y⌉₊ - ⌈Y⌉₊) step,
        sourceGridBadStarts ℓ t (T/2) ⊆ fermatBitShortBadStarts A X := by
  let Q := 12/Real.log 2
  let K := 24*Q^2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hX := tendsto_fermatBitScale_atTop.atTop_div_const (by norm_num : (0:ℝ)<2)
  have hLog := Real.tendsto_log_atTop.comp hX
  filter_upwards [chosen_reference_grid_upper_sqrt_scale D 1 zero_lt_one,
    hX.eventually (source_decay_absorbs_log_powers 1 K 1 hK.le zero_lt_one),
    hX.eventually (source_decay_absorbs_log_powers D (2^(D+1)*A) 1 (by positivity) zero_lt_one),
    hLog.eventually_ge_atTop 1, hX.eventually_ge_atTop 2, eventually_ge_atTop (4:ℕ)]
    with ℓ hGrid hLen hErr hlog hX' hℓ
  dsimp only
  intro t ht p hp
  let Y := fermatBitScale ℓ
  let X := Y/2
  let S := fermatPredictionCap (1/4) X
  let L := Real.log X
  let T := Real.sqrt Y/(Real.log Y)^D
  have hX₂ : 2 ≤ X := hX'
  have hX₀ : 0 < X := by linarith
  have hY₀ : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hL₁ : 1 ≤ L := hlog
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hS₁ : 1 ≤ S := one_le_fermatPredictionCap _ (by linarith)
  have hS₀ : 0 < S := zero_lt_one.trans_le hS₁
  have hYlog : Real.log Y = L+Real.log 2 := by
    dsimp [L,X]
    rw [Real.log_div hY₀.ne' (by norm_num)]
    ring
  have hYlog₀ : 0 < Real.log Y := by linarith
  have hrel : L = (((ℓ:ℝ)/2)-1)*Real.log 2 := by
    rw [← add_sub_cancel_right L (Real.log 2),← hYlog,log_fermatBitScale]
    ring
  have hℓ' : (4:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓL : (ℓ:ℝ)+8 ≤ Q*L := by
    rw [hrel]
    dsimp [Q]
    field_simp
    nlinarith
  have hYsqrt : Real.sqrt Y ≤ 2*Real.sqrt X := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    have h := Real.sq_sqrt hX₀.le
    dsimp [X] at *
    nlinarith
  have hsqrt' : Real.sqrt X ≤ Real.sqrt Y := Real.sqrt_le_sqrt (by dsimp [X]; linarith)
  have hLim : K*L ≤ S := by
    change K*L^1*Real.exp (-(L^(1/4 : ℝ))) ≤ 1 at hLen
    rw [pow_one,Real.exp_neg,← div_eq_mul_inv] at hLen
    exact (div_le_iff₀ (Real.exp_pos _)).1 hLen |>.trans_eq (by rw [one_mul]; rfl)
  have hTgt : (t:ℝ) ≤ 10*Real.sqrt X*S*L := by
    have hGrid' := hGrid t (by simpa only [one_mul,fermatBitScale] using ht)
    change (t:ℝ) ≤ (11*((ℓ:ℝ)+8)^2+1*((ℓ:ℝ)+8)/2)*Real.sqrt Y at hGrid'
    have ha : 0 ≤ (ℓ:ℝ)+8 := by positivity
    have ha' : (ℓ:ℝ)+8 ≤ ((ℓ:ℝ)+8)^2 := by nlinarith
    have hb : 0 ≤ 11*((ℓ:ℝ)+8)^2+1*((ℓ:ℝ)+8)/2 := by positivity
    have hp := pow_le_pow_left₀ ha hℓL 2
    have hcoeff : 2*(11*((ℓ:ℝ)+8)^2+1*((ℓ:ℝ)+8)/2) ≤ K*L^2 := by
      rw [mul_pow] at hp
      dsimp [K]
      nlinarith
    calc
      _ ≤ (11*((ℓ:ℝ)+8)^2+1*((ℓ:ℝ)+8)/2)*(2*Real.sqrt X) :=
        hGrid'.trans (mul_le_mul_of_nonneg_left hYsqrt hb)
      _ ≤ (K*L^2)*Real.sqrt X := by
        rw [← mul_assoc, mul_comm _ (2 : ℝ)]
        exact mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
      _ ≤ (S*L)*Real.sqrt X := by
        rw [pow_two,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLim hL₀.le)
          (Real.sqrt_nonneg _)
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hS₀.le hL₀.le) (Real.sqrt_nonneg X)]
  have hErr' : A*(Real.log Y)^D*2 ≤ S^4*L := by
    change 2^(D+1)*A*L^D*Real.exp (-(L^(1/4 : ℝ))) ≤ 1 at hErr
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at hErr
    have hp := pow_le_pow_left₀ hYlog₀.le (show Real.log Y ≤ 2*L by linarith) D
    have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*A by positivity)
    rw [mul_pow] at h
    have h₁ : A*(Real.log Y)^D*2 ≤ S := by
      dsimp only [S,fermatPredictionCap]
      rw [pow_succ] at hErr
      nlinarith only [h,hErr]
    exact h₁.trans (by
      have hPow : S ≤ S^4 := by
        rw [show (4:ℕ)=1+3 by decide,pow_add,pow_one]
        exact le_mul_of_one_le_right hS₀.le (one_le_pow₀ hS₁)
      exact hPow.trans (le_mul_of_one_le_right (by positivity) hL₁))
  have hThresh : A*Real.sqrt X/(S^4*L) ≤ T/2 := by
    have hD₀ : 0 < (Real.log Y)^D := pow_pos hYlog₀ _
    have hE₀ : 0 < S^4*L := by positivity
    change _ ≤ (Real.sqrt Y/(Real.log Y)^D)/2
    rw [div_div]
    apply (div_le_div_iff₀ hE₀ (by positivity)).mpr
    calc
      _ ≤ (A*(Real.log Y)^D*2)*Real.sqrt Y := by
        convert mul_le_mul_of_nonneg_left hsqrt' (by positivity : 0 ≤ A*(Real.log Y)^D*2) using 1
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hErr' (Real.sqrt_nonneg _)).trans_eq (by ring)
  have ⟨hpRange,hpBad⟩ := mem_filter.mp hp
  have hpR : p ∈ Icc ⌈X⌉₊ ⌊3*X⌋₊ := by
    exact mem_Icc.mpr ⟨(mem_Icc.mp hpRange).1,(mem_Icc.mp hpRange).2.trans
      (Nat.floor_mono (show Y ≤ 3*X by dsimp [X]; linarith))⟩
  apply mem_filter.mpr
  refine ⟨hpR,(t:ℝ),Nat.cast_nonneg _,hTgt,?_⟩
  exact hThresh.trans_lt (by simpa only [primeWindowCount_eq_successor,fermatShortCountError] using hpBad)

/-- The actual polynomial-size shifted grid satisfies the absolute
exception budget, using only (3.3) at the fixed coefficient exponent
`ν=1/4`. -/
theorem absoluteGridExceptionBounds_of_restartShortCount (hshort : FermatRestartShortCount (1/4)) :
    AbsoluteGridExceptionBounds := by
  intro D
  obtain ⟨A,hA,h⟩ := hshort (3/4-9845/14012) (by norm_num)
  let B (ℓ : ℕ) := (fermatBitShortBadStarts A (fermatBitScale ℓ/2)).card
  have hset := eventually_bitGridBound A hA D
  have hgrid := integer_source_controls_polynomial_prime_grid D 1 zero_lt_one B
    (hset.mono (fun ℓ hℓ t ht => by
      have hh := hℓ t (by simpa only [one_mul,fermatBitScale] using ht)
      simpa only [one_mul,fermatBitScale,B] using card_le_card hh))
  have hX := tendsto_fermatBitScale_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [hgrid,hX.eventually h,
    eventually_bitPolynomial_le_scale_rpow (46*A) (1/4) (by positivity) (by norm_num)
      (D+2+(D+1)),
    eventually_ge_atTop (1:ℕ)] with ℓ hG hB hp hℓ
  let Y := fermatBitScale ℓ
  let X := Y/2
  let z := (ℓ:ℝ)+8
  have hY₀ : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hℓ₁ : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hz : 1 ≤ z := by dsimp [z]; linarith
  have hX₀ : 0 ≤ X := by dsimp [X]; positivity
  have hXB : X ≤ Y := by dsimp [X]; linarith
  have hB' : (B ℓ : ℝ) ≤ A*Y^(3/4 : ℝ) := by
    have hb : (B ℓ:ℝ) ≤ A*X^(9845/14012+(3/4-9845/14012) : ℝ) := hB
    norm_num at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX₀ hXB (by norm_num)) hA.le)
  have hQ : 44/1*z^(D+2)+2 ≤ 46*z^(D+2) := by
    have hpow : 1 ≤ z^(D+2) := one_le_pow₀ hz
    linarith
  refine hG.trans ?_
  rw [one_mul]
  apply (le_div_iff₀ (pow_pos (by linarith : (0:ℝ)<ℓ) _)).2
  have hℓpow := pow_le_pow_left₀ (by linarith : (0:ℝ)≤ℓ)
    (by dsimp [z]; linarith : (ℓ:ℝ)≤z) (D+1)
  calc
    _ ≤ (46*z^(D+2))*(A*Y^(3/4 : ℝ))*z^(D+1) := by
      have hZ : 0 ≤ 44/1*z^(D+2)+2 := by positivity
      exact mul_le_mul (mul_le_mul hQ hB' (Nat.cast_nonneg _) (by positivity)) hℓpow
        (by positivity) (by positivity)
    _ = (46*A*z^(D+2+(D+1)))*Y^(3/4 : ℝ) := by rw [pow_add]; ring
    _ ≤ Y^(1/4 : ℝ)*Y^(3/4 : ℝ) := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hY₀.le _)
    _ = Y := by rw [← Real.rpow_add hY₀]; norm_num

end FermatRank
