module
public import FermatSmallMomentRH
public import FermatSmallRankLimits

@[expose] public section

/-! # Prime-valued starts and arbitrary real caps in (1.5a) -/

namespace FermatRank
open Filter Finset
open scoped Topology

/-- The manuscript uses a real upper bound K, while the overlaps count
integer ranks. Rounding the cap down preserves both terms in the bound. -/
theorem fermatRankExcessMean_le_two_gap_rates_of_prime_rule_rh (hRH : RiemannHypothesis)
    (r : ℝ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (K : ℝ) (rank : ℕ → ℕ), 1 ≤ K → K ≤ X ^ (1 / 20 : ℝ) →
        (∀ i ∈ primeStartIndices X, 1 ≤ rank (nthPrime i) ∧ (rank (nthPrime i) : ℝ) ≤ K) →
        fermatRankExcessMean X r (fun i => rank (nthPrime i)) ≤ C *
          (K ^ (2 * r) * X ^ (-87 / 100 + ε) + K * X ^ (-93 / 100 + (2 * r - 1) / 15 + ε)) := by
  obtain ⟨C, hC, h⟩ := fermatRankExcessMean_le_two_gap_rates_rh hRH r hr ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with X hX h K rank hK hKcap hrank
  have hX0 : 0 ≤ X := by linarith
  have hfloor : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le (by linarith)
  refine (h ⌊K⌋₊ (fun i => rank (nthPrime i)) (hfloor.trans hKcap)
    (fun i hi => ⟨(hrank i hi).1, Nat.le_floor (hrank i hi).2⟩)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact add_le_add (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hfloor (by linarith)) (by positivity))
    (mul_le_mul_of_nonneg_right hfloor (by positivity))

private theorem eventually_small_cap_rh :
    ∀ᶠ X : ℝ in atTop, X ^ (1/20 : ℝ) ≤ Real.sqrt X / (128*Real.log X) := by
  filter_upwards [eventually_log_le_mul_rpow
    (show (0:ℝ) < 9/20 by norm_num) (show (0:ℝ) < 1/128 by norm_num),
    eventually_ge_atTop (2:ℝ)] with X hl hX
  have hx : 0 < X := by linarith
  have hL := Real.log_pos (by linarith : 1 < X)
  apply (le_div_iff₀ (by positivity : 0 < 128 * Real.log X)).2
  calc
    _ ≤ X^(1/20:ℝ)*(128*(1/128*X^(9/20:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by norm_num)) (by positivity)
    _ = X^(1/20:ℝ)*X^(9/20:ℝ) := by ring
    _ = Real.sqrt X := by rw [← Real.rpow_add hx,Real.sqrt_eq_rpow]; norm_num

/-- The bounded-rank conclusion, with the exponent printed in (1.5a). -/
theorem eventually_boundedRank_mean_excess_le_rh (hRH : RiemannHypothesis)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ rank : ℕ → ℕ,
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K) →
        fermatRankExcessMean X 1 rank ≤ C * X ^ (-259 / 300 + ε) := by
  obtain ⟨C,hC,h⟩ := eventually_fermatRankExcessMean_first_step_rh hRH 1 le_rfl ε hε
  refine ⟨C*K+1,by positivity,?_⟩
  filter_upwards [h,eventually_small_cap_rh,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).eventually
      (eventually_ge_atTop (K:ℝ))] with X hb hs hX hK rank hrank
  exact (hb K rank (hK.trans hs) hrank).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
      (by positivity) (by positivity))

/-- Under RH the uniform limit includes every fixed r at least one. -/
theorem tendsto_smallRank_fermatRankExcessMean_rh (hRH : RiemannHypothesis)
    (r : ℝ) (hr : 1 ≤ r) (K : ℝ → ℕ) (rank : ℝ → ℕ → ℕ)
    (hrank : ∀ᶠ X : ℝ in atTop, (K X : ℝ) ≤ X ^ (1 / 20 : ℝ) ∧
      ∀ i ∈ primeStartIndices X, 1 ≤ rank X i ∧ rank X i ≤ K X) :
    Tendsto (fun X => fermatRankExcessMean X r (rank X)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := eventually_fermatRankExcessMean_first_step_rh hRH r hr
    (1/4) (by norm_num)
  apply squeeze_zero' (Eventually.of_forall (fun X => fermatRankExcessMean_nonneg X r (rank X)))
    (g := fun X => C * X ^ (-(7/10:ℝ)))
  · filter_upwards [hrank,h,eventually_small_cap_rh,eventually_gt_atTop (0:ℝ)]
      with X hx hb hs hX
    refine (hb (K X) (rank X) (hx.1.trans hs) hx.2).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    refine (mul_le_mul_of_nonneg_right hx.1 (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hX]; norm_num
  · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7/10)).const_mul C

end FermatRank
