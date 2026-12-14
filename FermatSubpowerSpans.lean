module
public import FermatMainRH
public import FermatLogRankMean

@[expose] public section

/-! # One exceptional set for ranks below the growing prediction cap

The saving in the exceptional fraction absorbs prime normalization.
All remaining primes have the same span accuracy for every admissible rank.
-/

namespace FermatRank
open Filter Finset Real
open scoped Classical Topology

theorem eventually_log_power_le_prediction_cap {ν : ℝ} (hν : 0 < ν)
    (a C : ℝ) (ha : 0 ≤ a) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∀ p : ℝ, 2 ≤ p → p ≤ 2*X →
      C * log p ^ a ≤ fermatPredictionCap ν X := by
  have ht := (isLittleO_rpow_exp_atTop (a / ν)).tendsto_div_nhds_zero.comp
    ((tendsto_rpow_atTop hν).comp Real.tendsto_log_atTop)
  have hc : 0 < C * (2:ℝ)^a := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds (inv_pos.mpr hc)), eventually_ge_atTop (2:ℝ)]
    with X hh hX p hp hp2
  have hx : 0 < X := by linarith
  have hp0 : 0 < p := by linarith
  have hl := log_pos (show 1 < X by linarith)
  have hpl := log_pos (show 1 < p by linarith)
  have hpp : log p ≤ 2*log X := by
    have hv := log_le_log hp0 (hp2.trans (show 2*X ≤ X^2 by nlinarith))
    simpa only [log_pow,Nat.cast_ofNat] using hv
  change (log X ^ ν) ^ (a / ν) / exp (log X ^ ν) < (C * (2:ℝ)^a)⁻¹ at hh
  rw [← Real.rpow_mul hl.le, show ν * (a / ν) = a by field_simp] at hh
  have hh' := (lt_inv_mul_iff₀ hc).mp ((div_lt_iff₀ (exp_pos _)).mp hh)
  calc
    _ ≤ C * (2 * log X) ^ a := by gcongr
    _ = C * 2 ^ a * log X ^ a := by rw [Real.mul_rpow (by norm_num) hl.le,mul_assoc]
    _ ≤ _ := hh'.le

theorem eventually_subpower_span_cap_rh {ν : ℝ} (hν : ν < 1)
    (h : RiemannHypothesis) :
    ∀ᶠ X : ℝ in atTop, ∀ i ∈ primeStartIndices X,
      primeSpan i ⌊3 * Real.sqrt X * fermatPredictionCap ν X⌋₊ ≤ X ^ ((17/30+1/100) : ℝ) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (power_prime_supply_rh h (θ := 17/30) (by norm_num) (by norm_num))
  have hcoef := eventually_fermatPredictionCap_mul_log_le (ν := ν) (δ := 1/15) (A := 1/12)
    hν (by norm_num) (by norm_num)
  have htail := (tendsto_rpow_atTop (show (0 : ℝ) < (17/30+1/100) - 17/30 by norm_num)).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hcoef, htail, eventually_ge_atTop (max M (3 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hcoefX htailX hX hlog i hi
  have hX3 := (le_max_right M (3 : ℝ)).trans hX
  have hx : 0 < X := by linarith
  obtain ⟨hp, hp'⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
  let p : ℝ := nthPrime i
  let S := fermatPredictionCap ν X
  let K := ⌊3 * Real.sqrt X * S⌋₊
  have hS0 : 0 < S := Real.exp_pos _
  have hL0 : 0 < Real.log X := by linarith
  have hp0 : 0 < p := hx.trans hp
  have hl : 0 < Real.log p := Real.log_pos (by change 1 < (nthPrime i : ℝ); linarith)
  have hl' : Real.log p ≤ 2 * Real.log X := by
    have ht := Real.log_le_log hp0 hp'
    rw [Real.log_mul (by norm_num) hx.ne'] at ht
    have hn := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hcount := hM p ((le_max_left _ _).trans (hX.trans hp.le))
  have hK : (K : ℝ) ≤ p ^ (17/30 : ℝ) / (2*Real.log p) := by
    apply (le_div_iff₀ (show 0 < 2*Real.log p by positivity)).2
    calc
      _ ≤ (3 * Real.sqrt X * S) * (4 * Real.log X) := mul_le_mul
        (Nat.floor_le (by positivity)) (by linarith) (by positivity) (by positivity)
      _ = 12 * Real.sqrt X * (S * Real.log X) := by ring
      _ ≤ 12 * Real.sqrt X * ((1/12) * X ^ (1/15 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoefX (by positivity)
      _ = X ^ (17/30 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (12 : ℝ) * X ^ (1/2 : ℝ) *
          (1/12 * X ^ (1/15 : ℝ)) = X ^ (1/2 : ℝ) * X ^ (1/15 : ℝ) by ring,
          ← Real.rpow_add hx]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow hx.le hp.le (by norm_num)
  have hK' : K ≤ primeSuccessorCount (nthPrime i) (p ^ (17/30 : ℝ)) := by
    have ht : K ≤ Nat.primeCounting ⌊p+p^(17/30 : ℝ)⌋₊ - Nat.primeCounting ⌊p⌋₊ := by
      exact_mod_cast hK.trans hcount
    simpa only [primeSuccessorCount, p, Nat.floor_natCast] using ht
  calc
    _ ≤ p ^ (17/30 : ℝ) := (primeSpan_le_iff_le_primeSuccessorCount _ _ (by positivity)).2 hK'
    _ ≤ (2*X) ^ (17/30 : ℝ) := Real.rpow_le_rpow hp0.le hp' (by norm_num)
    _ ≤ 2 * X ^ (17/30 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
      exact mul_le_mul_of_nonneg_right (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (17/30 : ℝ) ≤ 1)) (by positivity)
    _ ≤ X ^ ((17/30+1/100) : ℝ) := calc
      _ ≤ X ^ ((17/30+1/100) - 17/30 : ℝ) * X ^ (17/30 : ℝ) := mul_le_mul_of_nonneg_right htailX (by positivity)
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

/-- The same set of exceptional prime indices works for every short rank. -/
theorem eventually_rank_span_exceptions {ν : ℝ} (hν : 0 < ν)
    (h : FermatRestartShortCount ν) :
    ∀ᶠ X : ℝ in atTop, ∃ bad : Finset ℕ, bad ⊆ primeStartIndices X ∧
      (bad.card : ℝ) ≤ X ^ (-77/260+1/100 : ℝ) * (primeStartIndices X).card ∧
      ∀ i ∈ primeStartIndices X \ bad, ∀ k : ℕ, 1 ≤ k →
        (k : ℝ) ≤ 3 * √X * fermatPredictionCap ν X →
        |primeSpan i k - (k : ℝ) * log (nthPrime i)| ≤
          4 * √X / (fermatPredictionCap ν X)^3 := by
  obtain ⟨A,hA,hbad⟩ := h (1/1000) (by norm_num)
  have hcap : Tendsto (fermatPredictionCap ν) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hν).comp Real.tendsto_log_atTop)
  have hsmall := eventually_log_le_mul_rpow
    (t := (-77/260+1/100)+1-(9845/14012+1/1000))
    (c := (4*A)⁻¹) (by norm_num) (by positivity)
  filter_upwards [hbad, hcap.eventually (eventually_ge_atTop A),
    eventually_primeStartIndices_card_lower, hsmall, eventually_gt_atTop (2:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ))] with X hcard hbig hpX hsmallX hX hL
  let S := fermatPredictionCap ν X
  have hx : 0 < X := by linarith
  have hl : 0 < log X := by linarith
  have hS : 1 ≤ S := one_le_fermatPredictionCap ν (by linarith)
  have hs : 0 < S := by linarith
  let B := (Icc ⌈X⌉₊ ⌊3*X⌋₊).filter fun n : ℕ => ∃ y : ℝ, 0 ≤ y ∧
    y ≤ 10 * √X * S * log X ∧ A * √X / (S^4 * log X) < fermatShortCountError n y
  let bad := (primeStartIndices X).filter fun i => nthPrime i ∈ B
  refine ⟨bad,filter_subset _ _,?_,?_⟩
  · have hinj : Function.Injective nthPrime := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
    have hsub : bad.image nthPrime ⊆ B := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    rw [← card_image_of_injective bad hinj]
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans (le_trans hcard ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpX (by positivity))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ = (4*A*log X) * X^(9845/14012+1/1000:ℝ) := by ring
      _ ≤ X^((-77/260+1/100)+1-(9845/14012+1/1000):ℝ) * X^(9845/14012+1/1000:ℝ) :=
        mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ (by positivity : 0 < 4*A)).mp hsmallX)
          (by positivity)
      _ = _ := by rw [← Real.rpow_add hx,sub_add_cancel,Real.rpow_add hx, Real.rpow_one]
  · intro i hi k hk hk'
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    obtain ⟨hp,hp'⟩ := (mem_primeStartIndices_iff hx.le i).mp hi
    have hp3 : (nthPrime i:ℝ) ≤ 3*X := by linarith
    apply abs_primeSpan_sub_rank_log_le_of_shortError hX hL hS hp hp3 hk hk'
    intro y hy hy'
    have herr : fermatShortCountError (nthPrime i) y ≤ A * √X / (S^4 * log X) := by
      by_contra! hn
      exact hi' (mem_filter.mpr ⟨hi,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hp.le,
        (Nat.le_floor_iff (by positivity : (0:ℝ) ≤ 3*X)).mpr hp3⟩,y,hy,hy',hn⟩⟩)
    refine herr.trans ?_
    calc
      _ ≤ S * √X / (S^4 * log X) := by gcongr
      _ = _ := by field_simp

end FermatRank
