module
public import FermatUnorderedPairs
public import FermatPrimePowerAverage
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-! # Prime number theorem normalizations for the unordered-pair asymptotic -/

namespace FermatRank

open Filter Finset Asymptotics
open scoped Topology

/-- The first square-root moment of the uniform measure on `[1,2]`. -/
noncomputable def dyadicSquareRootMean : ℝ := ((2 : ℝ) ^ (3 / 2 : ℝ) - 1) / (3 / 2)

/-- Natural scale for the number of ordered forward partners. -/
noncomputable def pairCountScale (X : ℝ) : ℝ :=
  (dyadicPrimeValues X).card * Real.sqrt X

theorem dyadicSquareRootMean_pos : 0 < dyadicSquareRootMean := by
  unfold dyadicSquareRootMean
  exact div_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))) (by norm_num)

/-- The weighted mean over actual prime values follows from the pinned
weighted prime number theorem. -/
theorem tendsto_dyadicPrimeSquareRootMean :
    Tendsto (fun X => (∑ p ∈ dyadicPrimeValues X, Real.sqrt (p : ℝ)) / pairCountScale X)
      atTop (𝓝 dyadicSquareRootMean) := by
  obtain ⟨C, _, h⟩ := eventually_primeStartPowerMean_sub_le (s := (1/2 : ℝ)) (by norm_num) (by norm_num)
  apply tendsto_iff_dist_tendsto_zero.2
  have hlim : Tendsto (fun X : ℝ => C / Real.log X) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with X hX h0
  have heq : (∑ p ∈ dyadicPrimeValues X, Real.sqrt (p : ℝ)) / pairCountScale X =
      primeStartPowerMean X (1/2) := by
    unfold pairCountScale primeStartPowerMean
    rw [card_dyadicPrimeValues_eq X h0, Real.sqrt_eq_rpow, mul_comm]
    have hsum := sum_primeStartIndices_eq_sum_prime_values h0 (fun p => (p : ℝ) ^ (1/2 : ℝ))
    simpa only [dyadicPrimeValues, Real.sqrt_eq_rpow] using
      congrArg (fun t : ℝ => t / (X ^ (1/2 : ℝ) * (primeStartIndices X).card)) hsum.symm
  rw [Real.dist_eq, heq]
  norm_num [dyadicSquareRootMean] at hX ⊢
  exact hX

/-- The main quadratic normalization has one fewer prime in the second
factor. The omitted diagonal changes the normalized linear count by a
vanishing term. -/
theorem tendsto_dyadicPrimeCount_sub_one_mul_log_div :
    Tendsto (fun X : ℝ => ((dyadicPrimeValues X).card - 1 : ℝ) * Real.log X / X)
      atTop (𝓝 1) := by
  obtain ⟨C, _, h⟩ := eventually_primeStartIndices_card_discrepancy
  have hlim : Tendsto (fun X : ℝ => C / Real.log X) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul C
  have hmain : Tendsto (fun X : ℝ => (dyadicPrimeValues X).card * Real.log X / X)
      atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
    filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with X hX h0
    have hx : 0 < X := by linarith
    have hL : 0 < Real.log X := Real.log_pos (by linarith)
    rw [Real.dist_eq, card_dyadicPrimeValues_eq X hx.le]
    have heq : (primeStartIndices X).card * Real.log X / X - 1 =
        (((primeStartIndices X).card : ℝ) - X / Real.log X) * (Real.log X / X) := by
      field_simp
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg hL.le hx.le)]
    calc
      _ ≤ (C * (X / Real.log X ^ 2)) * (Real.log X / X) :=
        mul_le_mul_of_nonneg_right hX (by positivity)
      _ = C / Real.log X := by field_simp
  have hlog : Tendsto (fun X : ℝ => Real.log X / X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  simpa only [sub_mul, one_mul, sub_div, sub_zero] using hmain.sub hlog

private theorem cast_choose_two {n : ℕ} (hn : 1 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have h := Nat.add_one_mul_choose_eq (n - 1) 1
  rw [hn', Nat.choose_one_right] at h
  have hr : (n : ℝ) * ↑(n - 1) = (n.choose 2 : ℝ) * 2 := by exact_mod_cast h
  rw [Nat.cast_sub hn, Nat.cast_one] at hr
  linarith

/-- A limit on the partner-count scale gives the unordered hit proportion.
The factor two comes from the exact binomial denominator. -/
theorem tendsto_unorderedPairFraction_of_count {L : ℝ} (count : ℝ → ℝ)
    (h : Tendsto (fun X => count X / pairCountScale X) atTop (𝓝 L)) :
    Tendsto (fun X => (count X / (unorderedDyadicPrimePairs X).card) / (Real.log X / Real.sqrt X))
      atTop (𝓝 (2 * L)) := by
  have hcount := tendsto_dyadicPrimeCount_sub_one_mul_log_div
  have htwo : Tendsto (fun X : ℝ => 2 / (((dyadicPrimeValues X).card - 1 : ℝ) * Real.log X / X))
      atTop (𝓝 2) := by
    have hd := (tendsto_const_nhds (x := (2 : ℝ)) (f := (atTop : Filter ℝ))).div
      hcount (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [div_one] at hd
    exact hd
  refine (show Tendsto _ atTop (𝓝 (2 * L)) from
    (mul_comm L (2 : ℝ)) ▸ h.mul htwo).congr' ?_
  filter_upwards [hcount.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (2 : ℝ)] with X hN hX
  have hx : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 hx
  have hNs : (1 : ℝ) < (dyadicPrimeValues X).card := by
    have hp : 0 < ((dyadicPrimeValues X).card - 1 : ℝ) * Real.log X :=
      (div_pos_iff_of_pos_right hx).1 hN
    linarith only [(mul_pos_iff_of_pos_right hL).1 hp]
  have hn : 1 ≤ (dyadicPrimeValues X).card := by exact_mod_cast hNs.le
  rw [card_unorderedDyadicPrimePairs, cast_choose_two hn, pairCountScale]
  field_simp [hx.ne', hL.ne', hs.ne', (sub_pos.mpr hNs).ne', (zero_lt_one.trans hNs).ne']
  rw [Real.sq_sqrt hx.le]

end FermatRank
