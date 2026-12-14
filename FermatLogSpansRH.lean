module
public import FermatSubpowerSpans
public import FermatPowerRankMeanTransfer

@[expose] public section

/-! # The logarithmic continuum and the square-root endpoint of the power law -/

namespace FermatRank
open Filter Finset Real
open scoped Classical Topology

/-- Given any fixed log precision b, the two floor losses and the
short-interval discrepancy all fit in five times √p / (log p)^b. -/
theorem eventually_log_rank_spans_rh (h : RiemannHypothesis) (c γ b : ℝ)
    (hc : 0 < c) (hγ : γ < 1) (hb : 0 ≤ b) :
    ∀ᶠ X : ℝ in atTop, ∃ bad : Finset ℕ, bad ⊆ primeStartIndices X ∧
      (bad.card : ℝ) ≤ X ^ (-77/260+1/100 : ℝ) * (primeStartIndices X).card ∧
      (∀ i ∈ bad, primeSpan i (fermatLogRank c γ (nthPrime i)) ≤ X ^ (17/30+1/100 : ℝ)) ∧
      ∀ i ∈ primeStartIndices X \ bad,
        |primeSpan i (fermatLogRank c γ (nthPrime i)) -
          c * (√(nthPrime i:ℝ) * log (nthPrime i) ^ (1-γ))| ≤
            5 * (√(nthPrime i:ℝ) * log (nthPrime i) ^ (-b)) := by
  let ν : ℝ := 1/4
  have hn : 0 < ν := by unfold ν; norm_num
  have hn' : ν < 1 := by unfold ν; norm_num
  have hex := eventually_rank_span_exceptions hn
    (fermatRestartShortCount_of_RH hn (by unfold ν; norm_num) h)
  filter_upwards [hex, eventually_subpower_span_cap_rh hn' h,
    eventually_log_power_le_prediction_cap hn (1-γ) c (by linarith) hc,
    eventually_log_power_le_prediction_cap hn b 1 hb (by norm_num),
    eventually_fermatPredictionCap_mul_log_le (δ := 1/2) (A := 1/2) hn'
      (by norm_num) (by norm_num),
    eventually_one_le_fermatLogRank c γ hc, eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with X hbad hspan hk he hcap hone hX hL
  obtain ⟨B,hB,hcard,hgood⟩ := hbad
  let S := fermatPredictionCap ν X
  have hx : 0 < X := by linarith
  have hS : 1 ≤ S := one_le_fermatPredictionCap ν (by linarith)
  have hs : 0 < S := by linarith
  have hrank : ∀ i ∈ primeStartIndices X,
      (fermatLogRank c γ (nthPrime i):ℝ) ≤ 3*√X*S := by
    intro i hi
    obtain ⟨hp,hp'⟩ := (mem_primeStartIndices_iff hx.le i).mp hi
    let p : ℝ := nthPrime i
    have h2 : 2 ≤ p := hX.trans hp.le
    have hl : 1 ≤ log p := hL.trans (log_le_log hx hp.le)
    have hl' : 0 < log p := by linarith
    have hroot : √p ≤ 3*√X := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,sq_sqrt hx.le]
      change p ≤ 2*X at hp'
      linarith
    have hcoeff : c * log p ^ (-γ) ≤ S :=
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hl
        (show -γ ≤ 1-γ by linarith)) hc.le).trans (hk p h2 hp')
    calc
      _ ≤ c * √p * log p ^ (-γ) := Nat.floor_le (by positivity)
      _ = √p * (c * log p ^ (-γ)) := by ring
      _ ≤ _ := mul_le_mul hroot hcoeff (by positivity) (by positivity)
  refine ⟨B,hB,hcard,?_,?_⟩
  · intro i hi
    have hstart := hB hi
    have hh := Nat.le_floor (hrank i hstart)
    refine le_trans ?_ (hspan i hstart)
    unfold primeSpan
    exact sub_le_sub (Nat.cast_le.mpr
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.add_le_add_left hh i))) le_rfl
  · intro i hi
    obtain ⟨hp,hp'⟩ := (mem_primeStartIndices_iff hx.le i).mp (mem_sdiff.mp hi).1
    let p : ℝ := nthPrime i
    let k := fermatLogRank c γ (nthPrime i)
    have h2 : 2 ≤ p := hX.trans hp.le
    have hp0 : 0 < p := by linarith
    have hl : 0 < log p := log_pos (by linarith)
    have hprec : log p ^ b ≤ S := by simpa only [one_mul] using he p h2 hp'
    have hroot : √X ≤ √p := sqrt_le_sqrt hp.le
    have hlog : log p ≤ 2*log X := by
      have hv := log_le_log hp0 (hp'.trans (show 2*X ≤ X^2 by nlinarith))
      simpa only [log_pow,Nat.cast_ofNat] using hv
    have hscale : log p ≤ √p / log p ^ b := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ 2 * log X * S := mul_le_mul hlog hprec (by positivity) (by positivity)
        _ = 2 * (S * log X) := by ring
        _ ≤ 2 * (1/2 * X ^ (1/2:ℝ)) := mul_le_mul_of_nonneg_left hcap (by norm_num)
        _ = √X := by rw [Real.sqrt_eq_rpow]; ring
        _ ≤ _ := hroot
    have h₁ := hgood i hi k (hone _ hp.le) (hrank i (mem_sdiff.mp hi).1)
    have h₁' : 4 * √X / S^3 ≤ 4 * (√p / log p ^ b) := by
      rw [← mul_div_assoc]
      have hpw : log p ^ b ≤ S^3 := hprec.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hS (by decide : 1 ≤ (3:ℕ)))
      gcongr
    have h₂ : |(k:ℝ) * log p - c * (√p * log p ^ (1-γ))| ≤ log p := by
      rw [show 1-γ = -γ+1 by ring,Real.rpow_add hl, Real.rpow_one,
        show c * (√p * (log p ^ (-γ) * log p)) = c * √p * log p ^ (-γ) * log p by ring,
        ← sub_mul,abs_mul,abs_of_pos hl]
      have hf : (k:ℝ) ≤ c * √p * log p ^ (-γ) := Nat.floor_le (by positivity)
      rw [abs_of_nonpos (sub_nonpos.mpr hf)]
      exact mul_le_of_le_one_left hl.le (by
        have hh : c * √p * log p ^ (-γ) < (k:ℝ)+1 := Nat.lt_floor_add_one _
        linarith)
    change |primeSpan i k - c * (√p * log p ^ (1-γ))| ≤ 5 * (√p * log p ^ (-b))
    rw [Real.rpow_neg hl.le, ← div_eq_mul_inv]
    refine (abs_sub_le _ ((k:ℝ)*log p) _).trans ?_
    exact (add_le_add (h₁.trans h₁') (h₂.trans hscale)).trans_eq (by ring)

end FermatRank
