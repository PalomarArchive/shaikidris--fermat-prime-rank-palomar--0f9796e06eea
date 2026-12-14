module
public import FermatLogSpanCapRH
public import FermatLogDeficitRH
public import FermatSpanMomentSums

@[expose] public section

/-! # Logarithmic endpoint for the total work on the long spans -/

namespace FermatRank
open Filter Finset Real
open scoped Classical

theorem log_cap_subcritical_rank {X κ : ℝ} (hX : 4 ≤ X) (hL : 1 ≤ Real.log X)
    (hκ : 0 < κ) (i k : ℕ) (hi : i ∈ primeStartIndices X)
    (hcap : (k : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) :
    (k : ℝ) ≤ 8 * Real.sqrt X / Real.log X := by
  have hx : 0 < X := by linarith
  obtain ⟨hp, hpEnd⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
  have hpLog := hL.trans (Real.log_le_log hx hp.le)
  have hSqrt : Real.sqrt (nthPrime i : ℝ) ≤ 2 * Real.sqrt X := by
    apply (Real.sqrt_le_sqrt hpEnd).trans
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)])
      (Real.sqrt_nonneg _)
  calc
    _ ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ) := hcap
    _ ≤ 4 * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
        (by linarith)
    _ ≤ (4 * Real.sqrt (nthPrime i : ℝ)) / Real.log X :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (Real.log_le_log hx hp.le)
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hSqrt]) (by linarith)

/-- Only the ratio of the largest to the first active length enters the
number of occupied dyadic bins. -/
theorem log_relative_bins_le {L : ℝ} (hL : 3 ≤ L) (hl : 1 ≤ log L) :
    ((Nat.log 2 ⌊L^4⌋₊ + 1:ℕ):ℝ) ≤ (4/log 2+1)*log L := by
  have h0 : 0 < L := by linarith
  have h2 : 0 < log 2 := by exact Real.log_pos (by norm_num)
  have hJ : 0 < ⌊L^4⌋₊ := Nat.floor_pos.mpr (one_le_pow₀ (by linarith))
  let j := Nat.log 2 ⌊L^4⌋₊
  have hpow : (2:ℝ)^j ≤ L^4 :=
    (show (2:ℝ)^j ≤ (⌊L^4⌋₊:ℝ) by exact_mod_cast Nat.pow_log_le_self 2 hJ.ne').trans
      (Nat.floor_le (by positivity))
  have h := log_le_log (by positivity) hpow
  rw [log_pow,log_pow] at h
  have hj : (j:ℝ) ≤ 4/log 2*log L := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ h2).mpr
    simpa using h
  push_cast
  change (j:ℝ)+1 ≤ _
  linarith

/-- The work estimate before dividing by the number of prime starts.
The first-step count is isolated so that the one-sided short-window
argument is independent of the long-window summation. -/
theorem eventually_log_long_sum_rh (hrh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ (rank : ℕ → ℕ) (K : ℕ),
      (K:ℝ) ≤ 8*√X/log X →
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K) →
      (∑ i ∈ primeStartIndices X, (fermatRankExcess i (rank i) : ℝ)) ≤
        (((primeStartIndices X).filter fun i => 1 < fermatStepsAtRank i (rank i)).card : ℝ) *
        1025^2 + B*K*(log X)^2*log (log X) := by
  obtain ⟨C,hC,hdef⟩ := eventually_fermatDeficit_card_log_rh hrh
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  refine ⟨(4/log 2+1)*3*C,by positivity,?_⟩
  filter_upwards [hdef,eventually_first_step_span_log_rh hrh,eventually_ge_atTop (4:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (3:ℝ)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (1:ℝ))]
    with X hdefX hspanX hX hL hl rank K hK hrank
  let P := √X
  let L := log X
  let H := ⌈1024*P⌉₊
  let J := ⌊L^4⌋₊
  let U := C*L^2*P
  have hx : 0 < X := by linarith
  have hp : 2 ≤ P := by have hh := sqrt_le_sqrt hX; norm_num at hh; exact hh
  have hp0 : 0 < P := by linarith
  have hl0 : 0 < L := by dsimp [L]; linarith
  have hw : 1024*P ≤ (H:ℝ) := Nat.le_ceil _
  have hH2 : 2 ≤ H := by exact_mod_cast (show (2:ℝ) ≤ H by linarith)
  have hHL : (H:ℝ)/P ≤ 1025 := by
    apply (div_le_iff₀ hp0).mpr
    have hu : (H:ℝ) < 1024*P+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hbudget : (K:ℝ) ≤ (H:ℝ)/(128*L) := by
    apply (le_div_iff₀ (by positivity : 0 < 128*L)).2
    linarith only [hw,(le_div_iff₀ hl0).mp hK]
  have hspan := hspanX K rank hK (fun i hi => (hrank i hi).2)
  have hscale (i : ℕ) (hi : i ∈ primeStartIndices X) :
      primeSpan i (rank i) ≤ (H:ℝ)*J := by
    have hL3 : 3 ≤ L := hL
    have hJ : L^3 ≤ (J:ℝ) := by
      have hfloor : L^4 < (J:ℝ)+1 := Nat.lt_floor_add_one _
      have hge : 1 ≤ L^3 := one_le_pow₀ (by linarith)
      linarith only [hfloor,hge,mul_le_mul_of_nonneg_right hL3 (show 0 ≤ L^3 by positivity)]
    exact (hspan i hi).1.trans (mul_le_mul (by linarith : 2*P ≤ (H:ℝ)) hJ (by positivity) (by positivity))
  have hdef' (Y : ℕ) (hY : H ≤ Y) (hy : (Y:ℝ) ≤ X^(3/5:ℝ)) :
      ((fermatDeficitStarts X Y).card:ℝ) ≤ U*(√X/Y)^(2*(1:ℝ)-1) := by
    have hlo : X^(1/2:ℝ) ≤ (Y:ℝ) := by
      rw [← sqrt_eq_rpow]
      exact (show P ≤ (H:ℝ) by linarith).trans (Nat.cast_le.mpr hY)
    refine (hdefX Y hlo hy).trans_eq ?_
    rw [show 2*(1:ℝ)-1=1 by norm_num,Real.rpow_one]
    dsimp only [U,L,P]
    have hpY : 0 < (Y:ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hlo
    field_simp
    nlinarith only [Real.sq_sqrt hx.le]
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hb := sum_fermatRankExcess_rpow_on_le_of_relative_bins
    (by linarith : 2 < X) (show 0 ≤ U by dsimp [U]; positivity) (le_refl (1:ℝ)) K H hH2
    hbudget rank hrank (fun i hi => (hspan i hi).2) hdef' J hscale (primeStartIndices X) (by exact fun _ hi => hi)
  simp only [Real.rpow_one,show 2*(1:ℝ) = 2 by norm_num,Real.rpow_two] at hb
  apply hb.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hHL 2) (by positivity)
  · refine (mul_le_mul_of_nonneg_right (log_relative_bins_le hL hl)
      (by positivity : 0 ≤ 3*K*U/P)).trans_eq ?_
    change (4/log 2+1)*log L*(3*K*(C*L^2*P)/P) = _
    dsimp only [L,P]
    field_simp

end FermatRank
