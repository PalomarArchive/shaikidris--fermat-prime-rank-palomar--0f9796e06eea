module
public import FermatPsiHighMass
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-! # High-strip pointwise decay from a zero-free gap and zero density -/

namespace FermatRank

open Filter Finset
open scoped Classical Topology

/-- Vinogradov--Korobov gap in uniform truncation-height form. -/
def FermatPsiVinogradovKorobovGap : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ fermatZetaZeros T,
    κ / ((Real.log T)^(2/3 : ℝ)*(Real.log (Real.log T))^(1/3 : ℝ)) ≤ 1-ρ.re

/-- Multiplicity-weighted high-strip density with a strict margin under
exponent two. The coefficient `49/25` allows slack beyond `39/20`. -/
def FermatPsiHighDensityBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ T : ℝ in atTop,
    ∀ η : ℝ, 0 ≤ η → η ≤ 21/100 →
      fermatPsiHighDensityCount T η ≤ C*T^((49/25)*η)*(Real.log T)^k

private theorem tendsto_fermatPsiTruncationHeight_atTop (ν : ℝ) :
    Tendsto (fermatPsiTruncationHeight ν) atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [eventually_ge_atTop (R^2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hX hL
  have hS : 1 ≤ fermatPredictionCap ν X :=
    Real.one_le_exp_iff.mpr (Real.rpow_nonneg (zero_le_one.trans hL) _)
  calc
    R ≤ Real.sqrt X := Real.le_sqrt_of_sq_le hX
    _ ≤ Real.sqrt X*((fermatPredictionCap ν X)^4*(Real.log X)^4) :=
      le_mul_of_one_le_right (Real.sqrt_nonneg X)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS) (one_le_pow₀ hL))
    _ = fermatPsiTruncationHeight ν X := by unfold fermatPsiTruncationHeight; ring

private theorem eventually_log_le_rpow {a : ℝ} (ha : 0 < a) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ c * L^a := by
  filter_upwards [(isLittleO_log_rpow_atTop ha).bound hc,eventually_ge_atTop (1 : ℝ)] with L h hL
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) _)] using h

private theorem vk_denominator_le {T L β : ℝ} (hT : 1 ≤ Real.log T) (hTL : Real.log T ≤ L)
    (hβ : β < 1/3) (hsmall : Real.log (Real.log T) ≤ (Real.log T)^(1-3*β)) :
    (Real.log T)^(2/3 : ℝ)*(Real.log (Real.log T))^(1/3 : ℝ) ≤ L^(1-β) := by
  have hT₀ : 0 < Real.log T := zero_lt_one.trans_le hT
  have hL₀ := hT₀.trans_le hTL
  calc
    _ ≤ (Real.log T)^(2/3 : ℝ)*((Real.log T)^(1-3*β))^(1/3 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.log_nonneg hT) hsmall (by norm_num))
        (Real.rpow_nonneg hT₀.le _)
    _ = (Real.log T)^(1-β) := by
      rw [← Real.rpow_mul hT₀.le,← Real.rpow_add hT₀]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow hT₀.le hTL (by linarith)

set_option maxHeartbeats 800000 in
/-- A zero-free gap and the stated density estimate yield the high-strip
pointwise input for every manuscript exponent `0 < ν < 1/3`. -/
theorem fermatPsiHighZeroTail_of_vinogradovKorobov_density {ν : ℝ}
    (hν : 0 < ν) (hν' : ν < 1/3)
    (hvk : FermatPsiVinogradovKorobovGap) (hdensity : FermatPsiHighDensityBound) :
    FermatPsiHighZeroTail ν := by
  let β := (ν+1/3)/2
  have hβν : ν < β := by dsimp [β]; linarith
  have hβ : β < 1/3 := by dsimp [β]; linarith
  have hβ₀ : 0 < β := hν.trans hβν
  obtain ⟨κ,hκ,hgap⟩ := hvk
  obtain ⟨C,hC,k,hcount⟩ := hdensity
  let c := κ/200
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨β,c,6*C*Real.exp 1,hβν,hβ,hc,by positivity,?_⟩
  have ht : Tendsto (fermatPsiTruncationHeight ν) atTop atTop :=
    tendsto_fermatPsiTruncationHeight_atTop ν
  have hlogT := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : ℝ))
  have hnear := Real.tendsto_log_atTop.eventually
    (eventually_log_le_rpow (show 0 < 1-3*β by linarith) (show (0 : ℝ) < 1 by norm_num))
  have hLargeT := (hgap.and (hcount.and (hlogT.and hnear)))
  obtain ⟨R,hR⟩ := eventually_atTop.mp hLargeT
  have hk : (0 : ℝ) < (k:ℝ)+1 := by positivity
  have hAbsorb := Real.tendsto_log_atTop.eventually (eventually_log_le_rpow hβ₀
    (div_pos hc hk))
  have hScales := eventually_fermatPsiStripScales (ν := ν) (δ := 1/200)
    (by linarith : ν < 1) (by norm_num) (by norm_num)
  filter_upwards [hScales,ht.eventually (eventually_ge_atTop R),hAbsorb,
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with X hscale hR₀ hAbs hX hL T hT j hj x hx
  let L := Real.log X
  let d := fermatShortPsiGridLength ν X j
  let G := κ*L^β
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hRT : R ≤ T := hR₀.trans hT.1
  have ⟨hgapT,hcountT,hlogT',hnearT⟩ := hR T hRT
  have hT₀ : 0 < T := by
    have hTL' : 0 < Real.log T := zero_lt_one.trans hlogT'
    by_contra! hn
    have := (hscale T hT).1.antisymm' hn
    simp [this] at hTL'
  have hT' := (hscale T hT).2.1
  have hd := ((hscale T hT).2.2 j hj).1
  have hlogT'' : Real.log T ≤ (1/2+1/200)*L := by
    have hlog_le := Real.log_le_log hT₀ hT'
    rw [Real.log_rpow hX₀] at hlog_le
    exact hlog_le
  have hTL : Real.log T ≤ L := by linarith
  have hgap' (ρ : ℂ) (hρ : ρ ∈ fermatPsiHighZeros T) : G ≤ (1-ρ.re)*L := by
    have hden := vk_denominator_le hlogT'.le hTL hβ (by simpa using hnearT)
    have hden₀ : 0 < (Real.log T)^(2/3 : ℝ)*(Real.log (Real.log T))^(1/3 : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hlogT') _)
        (Real.rpow_pos_of_pos (Real.log_pos hlogT') _)
    have hb := hgapT ρ (mem_filter.mp hρ).1
    have hp := Real.rpow_pos_of_pos hL₀ (1-β)
    have h := div_le_div_of_nonneg_left hκ.le hden₀ hden
    have he : L^β*L^(1-β) = L := by rw [← Real.rpow_add hL₀]; simp
    calc
      G = (κ/L^(1-β))*L := by
        rw [div_mul_eq_mul_div₀]
        exact (eq_div_iff hp.ne').2 (by dsimp [G]; rw [mul_assoc,he])
      _ ≤ (1-ρ.re)*L := mul_le_mul_of_nonneg_right (h.trans hb) hL₀.le
  have hcount' (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 21/100) :
      fermatPsiHighDensityCount T η ≤
        (C*L^k)*Real.exp ((99/100)*η*L) := by
    have hp : T^((49/25)*η) ≤ Real.exp ((99/100)*η*L) := by
      rw [Real.rpow_def_of_pos hT₀]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right hlogT'' hη
      have hh' := mul_nonneg hL₀.le hη
      nlinarith only [hh,hh']
    have hlogpow : (Real.log T)^k ≤ L^k := pow_le_pow_left₀ (by linarith) hTL _
    have hlogpow₀ : 0 ≤ (Real.log T)^k := pow_nonneg (by linarith) _
    refine (hcountT η hη hη').trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hp hC.le) hlogpow hlogpow₀ (by positivity)).trans_eq ?_)
    ring
  have hMass := fermatPsiHighMass_le_exp hL (by positivity : 0 ≤ C*L^k) hgap' hcount'
  have hLp : L^(k+1) * Real.exp (-G/100) ≤ Real.exp (-c*L^β) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hL₀,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ : ((k:ℝ)+1)*Real.log L ≤ c*L^β := by
      change Real.log L ≤ (c/((k:ℝ)+1))*L^β at hAbs
      have h := mul_le_mul_of_nonneg_left hAbs hk.le
      rwa [← mul_assoc,mul_div_cancel₀ _ hk.ne'] at h
    push_cast
    dsimp only [G,c] at *
    nlinarith only [h₁]
  refine (norm_fermatPsiHighZeroSum_le_weightedMass hX hd hx).trans
    ((mul_le_mul_of_nonneg_left hMass (by positivity : 0 ≤ 3*d*X)).trans ?_)
  rw [show (1-G/100 : ℝ) = 1 + (-G/100) by ring,Real.exp_add]
  calc
    _ = (6*C*Real.exp 1*(d*X))*(L^(k+1)*Real.exp (-G/100)) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLp (by positivity)

end FermatRank
