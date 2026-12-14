module
public import FermatRestartError
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-! # A simultaneous exact hit from the short prime-count estimate -/

namespace FermatRank

open Filter Asymptotics
open scoped Topology

/-- The coefficient cap is at least one throughout the real scale. -/
theorem one_le_fermatPredictionCap (ν : ℝ) {X : ℝ} (hX : 1 ≤ X) : 1 ≤ fermatPredictionCap ν X :=
  Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hX) _)

/-- The growing coefficient cap times the logarithm is below every fixed
positive power of the dyadic scale, with any prescribed prefactor. -/
theorem eventually_fermatPredictionCap_mul_log_le {ν δ A : ℝ} (hν : ν < 1)
    (hδ : 0 < δ) (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop, fermatPredictionCap ν X * Real.log X ≤ A * X ^ δ := by
  have hpow := ((tendsto_rpow_atTop (show 0 < 1-ν by linarith)).comp
    Real.tendsto_log_atTop).eventually (eventually_ge_atTop (4 / δ))
  have hlog := Real.tendsto_log_atTop.eventually ((isLittleO_iff.mp Real.isLittleO_log_id_atTop)
    (show 0 < δ/4 by positivity))
  have hbig := (tendsto_rpow_atTop (show 0 < δ/2 by positivity)).eventually
    (eventually_ge_atTop (1/A))
  filter_upwards [hpow, hlog, hbig, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hpowX hlogX hbigX hX hL
  have hx : 0 < X := by linarith
  let L := Real.log X
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hLlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hLpow : L ^ ν ≤ δ / 4 * L := by
    have hp : L ^ ν * L ^ (1-ν) = L := by
      rw [← Real.rpow_add hL0]
      ring_nf
      rw [Real.rpow_one]
    have hm := mul_le_mul_of_nonneg_left (show 4 / δ ≤ L ^ (1-ν) from hpowX)
      (Real.rpow_nonneg hL0.le ν)
    rw [hp] at hm
    have he : δ/4 * (L ^ ν * (4/δ)) = L ^ ν := by field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have hLlog' : Real.log L ≤ δ/4 * L := by
    change ‖Real.log L‖ ≤ δ/4 * ‖L‖ at hlogX
    simpa only [Real.norm_of_nonneg hLlog, Real.norm_of_nonneg hL0.le] using hlogX
  have hpowHalf : fermatPredictionCap ν X * L ≤ X ^ (δ/2) := by
    calc
      _ = Real.exp (L ^ ν + Real.log L) := by
        rw [Real.exp_add, Real.exp_log hL0]
        rfl
      _ ≤ _ := by
        rw [Real.rpow_def_of_pos hx]
        apply Real.exp_le_exp.mpr
        change L^ν + Real.log L ≤ L * (δ/2)
        linarith only [hLpow,hLlog']
  exact hpowHalf.trans (by
    have hp : 1 ≤ A * X ^ (δ/2) := by
      have h := (div_le_iff₀ hA).1 hbigX
      linarith
    have h := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hx.le (δ/2))
    rw [one_mul, mul_assoc, ← Real.rpow_add hx] at h
    simpa only [show δ/2+δ/2=δ by ring] using h)

private theorem tendsto_log_div_fermatPredictionCap {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun X : ℝ => Real.log X / fermatPredictionCap ν X) atTop (𝓝 0) := by
  have h := (isLittleO_rpow_exp_atTop ν⁻¹).tendsto_div_nhds_zero.comp
    ((tendsto_rpow_atTop hν).comp Real.tendsto_log_atTop)
  refine h.congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hX
  let L := Real.log X
  have hL : 0 ≤ L := by linarith
  change (L ^ ν) ^ ν⁻¹ / Real.exp (L ^ ν) = L / Real.exp (L ^ ν)
  rw [← Real.rpow_mul hL, mul_inv_cancel₀ hν.ne', Real.rpow_one]

/-- On the full dyadic prime block, the short prime-count discrepancy
forces the predictor to hit simultaneously for every admissible coefficient. -/
theorem eventually_fermatPredictionHit_of_shortCount {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ i ∈ primeStartIndices X,
      (∀ y : ℝ, 0 ≤ y → y ≤ 10 * Real.sqrt X * fermatPredictionCap ν X * Real.log X →
        fermatShortCountError (nthPrime i) y ≤ Real.sqrt X /
          ((fermatPredictionCap ν X)^3 * Real.log X)) →
      ∀ c : ℝ, fermatRestartAdmissible (fermatPredictionCap ν X) i c → fermatPredictionHit i c := by
  have hs := eventually_fermatPredictionCap_mul_log_le (ν := ν) (δ := 1/12) (A := 1)
    hν' (by norm_num) (by norm_num)
  have h1 := (tendsto_log_div_fermatPredictionCap hν).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/32 by norm_num))
  have h2 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/4 by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/400 by norm_num))
  filter_upwards [hs, h1, h2, eventually_ge_atTop (3 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with X hsX h1X h2X hX hL i hi hcount c hc
  let S := fermatPredictionCap ν X
  let P := Real.sqrt X
  let L := Real.log X
  have hx : 0 < X := by linarith
  have hXX : 2 < X := by linarith
  have hS := one_le_fermatPredictionCap ν (show 1 ≤ X by linarith)
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hP : 0 < P := Real.sqrt_pos.2 hx
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hSL : S * L ≤ X ^ (1/12 : ℝ) := by simpa only [one_mul] using hsX
  have hsmall : S * L ≤ P := hSL.trans (by
    dsimp [P]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hS2 : S ≤ S^2 := by nlinarith only [mul_nonneg hS0.le (sub_nonneg.mpr hS)]
  have hsmall1 : L / S^2 < 1/32 :=
    (div_le_div_of_nonneg_left hL0.le hS0 hS2).trans_lt h1X
  have hsmall2 : S^3 * L^3 / P < 1/400 := by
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
  have hk : (fermatPredictionRank i c : ℝ) ≤ 3 * P * S :=
    (Nat.cast_le.mpr (fermatPredictionRank_le_cap hx.le hi hc)).trans (Nat.floor_le (by positivity))
  obtain ⟨hp, hp3⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
  have hspan := abs_primeSpan_sub_rank_log_le_of_shortError hXX hL hS hp
    (hp3.trans (by linarith)) hc.2.2 hk hcount
  apply fermatPredictionHit_of_abs_lt_one (by exact_mod_cast hXX.trans hp) hc.2.2
  exact (abs_fermatPrediction_error_le hXX hL hS hi hc hspan hsmall).trans_lt (by
    change 8*L/S^2 + 100*S^3*L^3/P < 1
    rw [show 8*L/S^2 + 100*S^3*L^3/P = 8*(L/S^2)+100*(S^3*L^3/P) by ring]
    linarith only [hsmall1, hsmall2])

end FermatRank
