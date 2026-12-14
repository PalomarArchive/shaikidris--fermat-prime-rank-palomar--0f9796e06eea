module
public import FermatPrimePowerAverage
@[expose] public section

/-!
# The logarithmic weight in the power-rank quadratic average

The logarithm of each starting prime varies by at most `log 2` over the
block. Reinstating its exact value preserves the one-inverse-logarithm error.
-/

namespace FermatRank

open Finset Filter

/-- The average of the normalized power-rank model with the literal
`(log p)^2` factor has the manuscript's coefficient. -/
theorem eventually_powerRank_quadraticModel_log_weight_coefficient (c β : ℝ)
    (hβ : 1 / 2 ≤ β) (hβ' : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |(c ^ 2 / 16 * ∑ i ∈ primeStartIndices X,
          (nthPrime i : ℝ) ^ (2 * β - 1) * Real.log (nthPrime i) ^ 2) /
        (X ^ (2 * β - 1) * Real.log X ^ 2 * (primeStartIndices X).card) -
        c ^ 2 * ((2 : ℝ) ^ (2 * β) - 1) / (32 * β)| ≤ C / Real.log X := by
  obtain ⟨C, hC, hmean⟩ := eventually_powerRank_quadraticModel_coefficient c β hβ hβ'
  let s := 2 * β - 1
  let B := 2 * Real.log 2 + Real.log 2 ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs : 0 ≤ s := by dsimp [s]; linarith
  refine ⟨C + c ^ 2 / 16 * ((2 : ℝ) ^ s * B), by positivity, ?_⟩
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hmean, eventually_primeStartIndices_card_lower, eventually_ge_atTop (2 : ℝ), hlog] with
    X hmeanX hcard hX hlogX
  let L := Real.log X
  have hx : 0 < X := by linarith
  have hL : 0 < L := by dsimp [L]; exact Real.log_pos (by linarith)
  let N : ℝ := (primeStartIndices X).card
  have hN : 0 < N := (div_pos hx (by positivity)).trans_le hcard
  let D := X ^ s * N
  have hD : 0 < D := by dsimp [D]; positivity
  let f (i : ℕ) := (nthPrime i : ℝ) ^ s
  let w (i : ℕ) := Real.log (nthPrime i) ^ 2 / L ^ 2
  let S := ∑ i ∈ primeStartIndices X, f i
  let W := ∑ i ∈ primeStartIndices X, f i * w i
  have hpoint (i : ℕ) (hi : i ∈ primeStartIndices X) :
      f i ≤ f i * w i ∧ f i * w i ≤ f i + X ^ s * ((2 : ℝ) ^ s * (B / L)) := by
    obtain ⟨hp, hp2⟩ := (mem_primeStartIndices_iff hx.le i).1 hi
    have hp0 : 0 < (nthPrime i : ℝ) := hx.trans hp
    have hlog1 : L ≤ Real.log (nthPrime i : ℝ) := Real.log_le_log hx hp.le
    have hlog2 : Real.log (nthPrime i : ℝ) ≤ L + Real.log 2 := by
      have h := Real.log_le_log hp0 hp2
      rw [Real.log_mul (by norm_num) hx.ne'] at h
      linarith
    have hwlo : 1 ≤ w i := by
      apply (le_div_iff₀ (by positivity : 0 < L ^ 2)).2
      rw [one_mul]
      exact pow_le_pow_left₀ hL.le hlog1 2
    have hlogSq : Real.log (nthPrime i : ℝ) ^ 2 ≤ (L + Real.log 2) ^ 2 :=
      pow_le_pow_left₀ (hL.le.trans hlog1) hlog2 2
    have hL1 : 1 ≤ L := hlogX
    have hExtra : Real.log 2 ^ 2 ≤ Real.log 2 ^ 2 * L := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hL1 (sq_nonneg (Real.log 2))
    have hwhi : w i - 1 ≤ B / L := by
      dsimp [w]
      apply (le_div_iff₀ hL).2
      have := (div_le_div_of_nonneg_right hlogSq (show 0 ≤ L ^ 2 by positivity))
      have hmul := mul_le_mul_of_nonneg_right this hL.le
      rw [sub_mul, one_mul]
      calc
        _ ≤ ((L + Real.log 2) ^ 2 / L ^ 2) * L - L := sub_le_sub_right hmul _
        _ = (2 * Real.log 2 * L + Real.log 2 ^ 2) / L := by field_simp; ring
        _ ≤ B := (div_le_iff₀ hL).2 (by dsimp [B]; nlinarith only [hExtra])
    have hf : 0 ≤ f i := by dsimp [f]; positivity
    have hfmax : f i ≤ X ^ s * (2 : ℝ) ^ s := calc
      _ ≤ (2 * X) ^ s := Real.rpow_le_rpow hp0.le hp2 hs
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le, mul_comm]
    constructor
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hwlo hf
    · have hdiff : f i * w i - f i = f i * (w i - 1) := by ring
      have hbound := mul_le_mul hfmax hwhi (sub_nonneg.mpr hwlo) (by positivity : 0 ≤ X ^ s * (2 : ℝ) ^ s)
      rw [← hdiff] at hbound
      linarith only [hbound, mul_assoc (X ^ s) ((2 : ℝ) ^ s) (B / L)]
  have hWSlo : S ≤ W := sum_le_sum (fun i hi => (hpoint i hi).1)
  have hWShi : W ≤ S + D * ((2 : ℝ) ^ s * (B / L)) := calc
    _ ≤ ∑ i ∈ primeStartIndices X, (f i + X ^ s * ((2 : ℝ) ^ s * (B / L))) :=
      sum_le_sum (fun i hi => (hpoint i hi).2)
    _ = _ := by dsimp [S, D, N]; rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have hWS : |W / D - S / D| ≤ (2 : ℝ) ^ s * (B / L) := by
    rw [← sub_div, abs_div, abs_of_pos hD, abs_of_nonneg (sub_nonneg.mpr hWSlo)]
    exact (div_le_iff₀ hD).2 (by linarith only [hWShi, mul_comm D ((2 : ℝ) ^ s * (B / L))])
  have hraw : (c ^ 2 / 16 * ∑ i ∈ primeStartIndices X,
      (nthPrime i : ℝ) ^ s * Real.log (nthPrime i) ^ 2) /
        (X ^ s * Real.log X ^ 2 * (primeStartIndices X).card) = c ^ 2 / 16 * (W / D) := by
    have heq : W = (∑ i ∈ primeStartIndices X, (nthPrime i : ℝ) ^ s * Real.log (nthPrime i) ^ 2) / L ^ 2 := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro i _
      dsimp [f, w]
      rw [mul_div_assoc]
    rw [heq]
    dsimp [D, N, L]
    ring
  change |c ^ 2 / 16 * (S / D) - c ^ 2 * ((2 : ℝ) ^ (2 * β) - 1) / (32 * β)| ≤ C / L at hmeanX
  rw [hraw]
  calc
    _ ≤ |c ^ 2 / 16 * (W / D) - c ^ 2 / 16 * (S / D)| +
        |c ^ 2 / 16 * (S / D) - c ^ 2 * ((2 : ℝ) ^ (2 * β) - 1) / (32 * β)| := abs_sub_le _ _ _
    _ ≤ c ^ 2 / 16 * ((2 : ℝ) ^ s * (B / L)) + C / L := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2 / 16)]
      exact add_le_add (mul_le_mul_of_nonneg_left hWS (by positivity)) hmeanX
    _ = _ := by ring

end FermatRank
