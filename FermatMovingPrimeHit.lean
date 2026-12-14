module
public import FermatRestartUniformHit
@[expose] public section

/-! # The simultaneous hit criterion beyond the dyadic endpoint -/

namespace FermatRank

open Filter Asymptotics
open scoped Topology

private theorem tendsto_moving_log_div_cap {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun X : ℝ => Real.log X / fermatPredictionCap ν X) atTop (𝓝 0) := by
  have h := (isLittleO_rpow_exp_atTop ν⁻¹).tendsto_div_nhds_zero.comp
    ((tendsto_rpow_atTop hν).comp Real.tendsto_log_atTop)
  refine h.congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hX
  have hx : 0 ≤ Real.log X := by linarith
  change ((Real.log X)^ν)^ν⁻¹ / Real.exp ((Real.log X)^ν) =
    Real.log X / Real.exp ((Real.log X)^ν)
  rw [← Real.rpow_mul hx, mul_inv_cancel₀ hν.ne', Real.rpow_one]

/-- At every actual prime in `(X,3X]`, the discrepancy test at the
original scale `X` suffices for a hit. A dyadic block containing the
prime is used only for the checked midpoint-error inequality. -/
theorem eventually_fermatPredictionHit_through_threeX_of_shortCount {ν : ℝ}
    (hν : 0 < ν) (hν' : ν < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ i : ℕ, X < (nthPrime i : ℝ) → (nthPrime i : ℝ) ≤ 3*X →
      (∀ y : ℝ, 0 ≤ y → y ≤ 10 * Real.sqrt X * fermatPredictionCap ν X * Real.log X →
        fermatShortCountError (nthPrime i) y ≤ Real.sqrt X /
          ((fermatPredictionCap ν X)^3 * Real.log X)) →
      ∀ c : ℝ, fermatRestartAdmissible (fermatPredictionCap ν X) i c → fermatPredictionHit i c := by
  have hs := eventually_fermatPredictionCap_mul_log_le (ν := ν) (δ := 1/12) (A := 1)
    hν' (by norm_num) (by norm_num)
  have h1 := (tendsto_moving_log_div_cap hν).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/128 by norm_num))
  have h2 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/4 by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/6400 by norm_num))
  have h3 := (tendsto_rpow_atTop (show (0 : ℝ) < 5/12 by norm_num)).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hs, h1, h2, h3, eventually_ge_atTop (3 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with
    X hsX h1X h2X h3X hX hL i hp hp3 hcount c hc
  let S := fermatPredictionCap ν X
  let P := Real.sqrt X
  let L := Real.log X
  let p : ℝ := nthPrime i
  let Z := max X (p/2)
  have hx : 0 < X := by linarith
  have hXX : 2 < X := by linarith
  have hS := one_le_fermatPredictionCap ν (show 1 ≤ X by linarith)
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hP : 0 < P := Real.sqrt_pos.2 hx
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hp0 : 0 < p := hx.trans hp
  have hXZ : X ≤ Z := le_max_left _ _
  have hZZ : 2 < Z := hXX.trans_le hXZ
  have hz0 : 0 < Z := hx.trans_le hXZ
  have hPZ : P ≤ Real.sqrt Z := Real.sqrt_le_sqrt hXZ
  have hz2 : Z ≤ 2*X := max_le (by linarith) (by change p ≤ 3*X at hp3; linarith)
  have hLZ : Real.log Z ≤ 2*L := by
    have ht := Real.log_le_log hz0 hz2
    rw [Real.log_mul (by norm_num) hx.ne'] at ht
    have hlog2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    dsimp [L]
    linarith
  have hLZlow : 2 ≤ Real.log Z := hL.trans (Real.log_le_log hx hXZ)
  have hiZ : i ∈ primeStartIndices Z := (mem_primeStartIndices_iff hz0.le i).2 ⟨
    max_lt hp (by linarith), by dsimp [Z]; linarith [le_max_right X (p/2)]⟩
  have hSL : S*L ≤ X^(1/12 : ℝ) := by simpa only [one_mul] using hsX
  have hsmall : S * Real.log Z ≤ Real.sqrt Z := calc
    _ ≤ S*(2*L) := mul_le_mul_of_nonneg_left hLZ hS0.le
    _ ≤ 2*X^(1/12 : ℝ) := by nlinarith only [hSL]
    _ ≤ P := by
      have ht := mul_le_mul_of_nonneg_right h3X (Real.rpow_nonneg hx.le (1/12 : ℝ))
      rw [← Real.rpow_add hx] at ht
      dsimp [P]
      rw [Real.sqrt_eq_rpow]
      norm_num at ht
      exact ht
    _ ≤ _ := hPZ
  have hS2 : S ≤ S^2 := by nlinarith only [mul_nonneg hS0.le (sub_nonneg.mpr hS)]
  have hsmall1 : L / S^2 < 1/128 := (div_le_div_of_nonneg_left hL0.le hS0 hS2).trans_lt h1X
  have hsmall2 : S^3 * L^3 / P < 1/6400 := by
    calc
      _ = (S*L)^3/P := by rw [mul_pow]
      _ ≤ (X ^ (1/12 : ℝ))^3 / P :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hSL 3) hP.le
      _ = X ^ (-(1/4) : ℝ) := by
        dsimp [P]
        rw [← Real.rpow_mul_natCast hx.le, Real.sqrt_eq_rpow, ← Real.rpow_sub hx]
        congr 1
        norm_num
      _ < _ := h2X
  have hroot : Real.sqrt p ≤ 2*P := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hx.le]
    change p ≤ 3*X at hp3
    linarith
  have hk : (fermatPredictionRank i c : ℝ) ≤ 3*P*S := calc
    _ ≤ c * Real.sqrt p := Nat.floor_le (mul_nonneg hc.1.le (Real.sqrt_nonneg _))
    _ ≤ S*(2*P) := mul_le_mul hc.2.1 hroot (Real.sqrt_nonneg _) hS0.le
    _ ≤ _ := by nlinarith only [mul_nonneg hP.le hS0.le]
  have hspan := abs_primeSpan_sub_rank_log_le_of_shortError hXX hL hS hp hp3 hc.2.2 hk hcount
  have he := abs_fermatPrediction_error_le hZZ hLZlow hS hiZ hc
    (hspan.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPZ (by norm_num)) (by positivity)))
    hsmall
  have hlimit : 8*Real.log Z/S^2 + 100*S^3*Real.log Z^3/Real.sqrt Z < 1 := by
    have hzlog0 : 0 ≤ Real.log Z := by linarith
    have hA : 8*Real.log Z/S^2 ≤ 16*(L/S^2) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLZ (by norm_num)) (by positivity)).trans_eq (by ring)
    have hB : 100*S^3*Real.log Z^3/Real.sqrt Z ≤ 800*(S^3*L^3/P) := calc
      _ ≤ 100*S^3*(2*L)^3/Real.sqrt Z :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hzlog0 hLZ 3)
          (by positivity)) (by positivity)
      _ ≤ 100*S^3*(2*L)^3/P := div_le_div_of_nonneg_left (by positivity) hP hPZ
      _ = _ := by ring
    linarith only [hA, hB, hsmall1, hsmall2]
  exact fermatPredictionHit_of_abs_lt_one (by exact_mod_cast hXX.trans hp) hc.2.2
    (he.trans_lt hlimit)

end FermatRank
