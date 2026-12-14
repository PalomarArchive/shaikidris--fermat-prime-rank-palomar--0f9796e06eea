module
public import FermatPsiZetaStrips
@[expose] public section

/-! # Height, grid-index, and high-zero scales for (3.3) -/

namespace FermatRank

open Filter Asymptotics
open scoped Topology

/-- A suitable common height for the two endpoints of the explicit
formula may be chosen within a factor two of the prescribed scale. -/
def fermatPsiAdmissibleHeight (ν X : ℝ) : Set ℝ :=
  Set.Icc (fermatPsiTruncationHeight ν X) (2*fermatPsiTruncationHeight ν X)

private theorem fermatPsiGridSize_le_scaled {ν X : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X) :
    (fermatShortPsiGridSize ν X : ℝ) ≤ 11*(fermatPredictionCap ν X)^5*Real.log X := by
  let S := fermatPredictionCap ν X
  let L := Real.log X
  have hS : 1 ≤ S := one_le_fermatPredictionCap ν hX
  have hS5 : 1 ≤ S^5 := one_le_pow₀ hS
  have hSL : 1 ≤ S^5*L := by simpa using mul_le_mul hS5 hL zero_le_one (by positivity)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 10*S^5*L by positivity)
  change (⌈10*S^5*L⌉₊ : ℝ) ≤ _
  linarith only [hc,hSL]

/-- The actual grid indices and the actual height have subpower loss.
The relative lengths lie between zero and one. -/
theorem eventually_fermatPsiStripScales {ν δ : ℝ} (hν : ν < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∀ᶠ X : ℝ in atTop, ∀ T ∈ fermatPsiAdmissibleHeight ν X,
      0 ≤ T ∧ T ≤ X^(1/2+δ) ∧
      ∀ j : ℕ, j ≤ fermatShortPsiGridSize ν X →
        let d := fermatShortPsiGridLength ν X j
        0 ≤ d ∧ d ≤ 1 ∧ d*X/fermatShortPsiScale ν X ≤ X^δ := by
  have hcap := eventually_fermatPredictionCap_mul_log_le (ν := ν) (δ := δ/5) (A := 1/2)
    hν (by positivity) (by norm_num)
  filter_upwards [hcap, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hcapX hX hL T hT
  let L := Real.log X
  let S := fermatPredictionCap ν X
  let P := Real.sqrt X
  let U := fermatShortPsiScale ν X
  let J := fermatShortPsiGridSize ν X
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hS1 : 1 ≤ S := one_le_fermatPredictionCap ν hx1
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hU : 0 < U := by dsimp [U,fermatShortPsiScale]; positivity
  have hSL0 : 0 ≤ S*L := by positivity
  have hT0 : 0 ≤ T := (show 0 ≤ fermatPsiTruncationHeight ν X by
    unfold fermatPsiTruncationHeight
    positivity).trans hT.1
  have hup : T ≤ X^(1/2+δ) := calc
    _ ≤ 2*fermatPsiTruncationHeight ν X := hT.2
    _ = 2*P*(S*L)^4 := by unfold fermatPsiTruncationHeight; rw [mul_pow]; ring
    _ ≤ 2*P*((1/2 : ℝ)*X^(δ/5 : ℝ))^4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hSL0 hcapX 4) (by positivity)
    _ = (1/8 : ℝ) * X^(1/2+4*δ/5) := by
      dsimp [P]
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le, Real.sqrt_eq_rpow]
      have he : X^(1/2+4*δ/5) = X^(1/2 : ℝ)*X^(δ/5*(4:ℕ) : ℝ) := by
        rw [← Real.rpow_add hx]
        congr 1
        push_cast
        ring
      rw [he]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (by norm_num : (1/8 : ℝ) ≤ 1)
      (by positivity)).trans (by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hJ : (J : ℝ) ≤ X^δ := calc
    _ ≤ 11*S^5*L := fermatPsiGridSize_le_scaled hx1 hL
    _ ≤ 11*S^5*L^5 := mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ (5 : ℕ) by norm_num)) (by positivity)
    _ = 11*(S*L)^5 := by rw [mul_pow]; ring
    _ ≤ 11*((1/2 : ℝ)*X^(δ/5 : ℝ))^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSL0 hcapX 5) (by norm_num)
    _ = (11/32 : ℝ)*X^δ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
      have he : δ/5*(5:ℕ) = δ := by push_cast; ring
      rw [he]
      ring
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (by norm_num : (11/32 : ℝ) ≤ 1) (Real.rpow_nonneg hx.le δ)
  refine ⟨hT0,hup,?_⟩
  intro j hj
  let d := fermatShortPsiGridLength ν X j
  have hjR : (j : ℝ) ≤ X^δ := (Nat.cast_le.mpr hj).trans hJ
  have hUP : U ≤ P := by
    dsimp [U,P,fermatShortPsiScale,S]
    simpa only [div_one] using div_le_div_of_nonneg_left (Real.sqrt_nonneg X) zero_lt_one
      (one_le_pow₀ hS1 : 1 ≤ S^4)
  have hd : 0 ≤ d := by dsimp [d,fermatShortPsiGridLength]; positivity
  have hd1 : d ≤ 1 := calc
    _ ≤ X^δ*P/X := div_le_div_of_nonneg_right
      (mul_le_mul hjR hUP hU.le (by positivity)) hx.le
    _ = X^(δ+1/2-1) := calc
      _ = X^δ*X^(1/2 : ℝ)/X^(1 : ℝ) := by rw [← Real.sqrt_eq_rpow,Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_sub hx]
    _ ≤ _ := by simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hx1 (show δ+1/2-1 ≤ (0 : ℝ) by linarith)
  have hindex : d*X/U = (j : ℝ) := by
    dsimp only [d, fermatShortPsiGridLength, U]
    field_simp
    exact mul_div_cancel_right₀ _ hU.ne'
  exact ⟨hd,hd1,hindex.trans_le hjR⟩

/-- The endpoint error at the actual truncation height costs at most
one weighted discrepancy budget per endpoint. -/
theorem fermatPsi_endpoint_budget {ν X T : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X)
    (hT : T ∈ fermatPsiAdmissibleHeight ν X) :
    X*(Real.log X)^2/T ≤ fermatShortPsiScale ν X := by
  let L := Real.log X
  let S := fermatPredictionCap ν X
  let P := Real.sqrt X
  let U := fermatShortPsiScale ν X
  have hx : 0 < X := by linarith
  have hP : 0 < P := Real.sqrt_pos.2 hx
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hS : 0 < S := Real.exp_pos _
  have hpos : 0 < fermatPsiTruncationHeight ν X := by unfold fermatPsiTruncationHeight; positivity
  have hU : 0 < U := by dsimp [U,fermatShortPsiScale]; positivity
  have hprod : fermatPsiTruncationHeight ν X * U = X*L^4 := by
    dsimp [fermatPsiTruncationHeight,U,fermatShortPsiScale,L]
    field_simp
    rw [Real.sq_sqrt hx.le]
    field_simp
    exact div_self hS.ne'
  apply (div_le_iff₀ (hpos.trans_le hT.1)).2
  calc
    _ ≤ X*L^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by norm_num)) hx.le
    _ = fermatPsiTruncationHeight ν X * U := hprod.symm
    _ ≤ _ := by rw [mul_comm U T]; exact mul_le_mul_of_nonneg_right hT.1 hU.le

/-- For an exponent strictly above `ν`, a log-exponential saving
absorbs the entire grid-index factor. -/
theorem eventually_fermatPsiHighGrid_absorb {ν β c : ℝ} (hν : 0 < ν)
    (hβ : ν < β) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop,
      (fermatShortPsiGridSize ν X : ℝ)*Real.exp (-c*(Real.log X)^β) ≤ 11 := by
  have hβ0 := hν.trans hβ
  have hpow := ((tendsto_rpow_atTop (show 0 < β-ν by linarith)).comp
    Real.tendsto_log_atTop).eventually (eventually_ge_atTop (10/c))
  have hlog := Real.tendsto_log_atTop.eventually
    ((isLittleO_iff.mp (isLittleO_log_rpow_atTop hβ0)) (show 0 < c/2 by positivity))
  filter_upwards [hpow,hlog, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hp hl hX hL
  let L := Real.log X
  let S := fermatPredictionCap ν X
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hpow' : L^ν ≤ (c/10)*L^β := by
    have hu := mul_le_mul_of_nonneg_left (show 10/c ≤ L^(β-ν) from hp)
      (Real.rpow_nonneg hL0.le ν)
    have he : L^ν * L^(β-ν) = L^β := by rw [← Real.rpow_add hL0]; congr 1; ring
    rw [he] at hu
    have hlEq : (c/10)*(L^ν*(10/c)) = L^ν := by field_simp
    rw [← hlEq]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hlog' : Real.log L ≤ (c/2)*L^β := by
    change ‖Real.log L‖ ≤ (c/2)*‖L^β‖ at hl
    have hl0 : 0 ≤ Real.log L := Real.log_nonneg (show 1 ≤ L from hL)
    rwa [Real.norm_of_nonneg hl0, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hl
  have hS : S^5*L ≤ Real.exp (c*L^β) := calc
    _ = Real.exp (5*L^ν+Real.log L) := by
      change Real.exp (L^ν)^5 * L = _
      have he : Real.exp (L^ν)^5 = Real.exp (5*L^ν) := by
        simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (L^ν) 5).symm
      rw [Real.exp_add,Real.exp_log hL0,he]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hpow',hlog'])
  calc
    _ ≤ (11*S^5*L)*Real.exp (-c*L^β) := mul_le_mul_of_nonneg_right
      (fermatPsiGridSize_le_scaled (by linarith) hL) (by positivity)
    _ ≤ 11*Real.exp (c*L^β)*Real.exp (-c*L^β) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hS (by norm_num)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, show c*L^β + -c*L^β = 0 by ring, Real.exp_zero, mul_one]

end FermatRank
