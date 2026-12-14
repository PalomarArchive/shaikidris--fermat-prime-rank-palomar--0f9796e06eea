module
public import FermatPsiDeficitTransfer
public import FermatPairExceptionalSource
@[expose] public section

/-!
# Short prime-count inputs common to the Fermat main theorems

One fixed positive parameter in the manuscript's short-count estimate (3.3)
supplies the short input for (1.5) and the whole prime-count input for (1.12).
The endpoint subcritical moment additionally uses the continuous estimate
(3.5) and pointwise prime supply at exponent `7/12`, as does (1.17).
-/

namespace FermatRank

open Filter Finset
open scoped Classical Topology

/-- Integer starts with a discrepancy at least `δ √X / log X` at some
length at most `H √X log X`. Here `H` and `δ` are fixed. -/
noncomputable def fermatFixedShortDiscrepancyStarts (X H δ : ℝ) : Finset ℕ :=
  (Icc ⌈X⌉₊ ⌊3*X⌋₊).filter fun n : ℕ => ∃ y : ℝ, 0 ≤ y ∧
    y ≤ H * Real.sqrt X * Real.log X ∧
    δ * Real.sqrt X / Real.log X ≤ fermatShortCountError n y

/-- The growing length range and shrinking error scale of (3.3)
simultaneously cover every fixed length coefficient and tolerance.
The exceptional exponent is retained. -/
theorem eventually_card_fixedShortDiscrepancyStarts_le_of_restartShortCount {ν : ℝ}
    (hν : 0 < ν) (hshort : FermatRestartShortCount ν)
    {H δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
      ((fermatFixedShortDiscrepancyStarts X H δ).card : ℝ) ≤ A * X^(9845/14012+ε) := by
  obtain ⟨A, hA, hs⟩ := hshort ε hε
  have hcap : Tendsto (fermatPredictionCap ν) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hν).comp Real.tendsto_log_atTop)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hs, hcap.eventually (eventually_ge_atTop (H/10)),
    hcap.eventually (eventually_gt_atTop (A/δ)), eventually_ge_atTop (2 : ℝ)] with X hsX hwidth htol hX
  let S := fermatPredictionCap ν X
  have hx : 0 < X := by linarith
  have hP := Real.sqrt_pos.2 hx
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hS : 1 ≤ S := one_le_fermatPredictionCap ν (by linarith)
  have hS4 : S ≤ S^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hS (show 1 ≤ (4 : ℕ) by norm_num)
  have hwidth' : H ≤ 10*S := by
    linarith only [(div_le_iff₀ (by norm_num : (0 : ℝ) < 10)).1 hwidth]
  have ht : A * Real.sqrt X / (S^4 * Real.log X) < δ * Real.sqrt X / Real.log X := by
    have hA' : A < δ*S^4 := ((div_lt_iff₀ hδ).1 htol).trans_le (by
      simpa only [mul_comm δ S] using mul_le_mul_of_nonneg_left hS4 hδ.le)
    calc
      _ < ((δ*S^4) * Real.sqrt X) / (S^4 * Real.log X) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hA' hP) (by positivity)
      _ = _ := by field_simp
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hsX
  intro n hn
  obtain ⟨hnI, y, hy0, hy, herr⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hnI, y, hy0, hy.trans ?_, ht.trans_le herr⟩
  calc
    _ ≤ (10*S) * Real.sqrt X * Real.log X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwidth' hP.le) hL.le
    _ = _ := by ring

/-- The short-count estimate (3.3) gives the exceptional set for the
actual forward windows in the unordered-pair asymptotic. -/
theorem sqrtLogPrimeExceptionalInput_of_restartShortCount {ν : ℝ}
    (hν : 0 < ν) (hshort : FermatRestartShortCount ν) : SqrtLogPrimeExceptionalInput := by
  intro a ha _ δ hδ
  obtain ⟨A, hA, h⟩ := eventually_card_fixedShortDiscrepancyStarts_le_of_restartShortCount hν hshort
    (H := 4*a) (δ := δ) (ε := 1/100) hδ (by norm_num)
  refine ⟨A, hA, ?_⟩
  filter_upwards [h, eventually_sqrtLogPairWindow_bound ha, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hX hw hX2 hL
  have hx : 0 ≤ X := by linarith
  have hL0 : 0 < Real.log X := by linarith
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hX.trans ?_)
  · intro p hp
    obtain ⟨hpP, hpBad⟩ := mem_filter.mp hp
    obtain ⟨_, hpX, hpEnd⟩ := (mem_dyadicPrimeValues_iff hx p).1 hpP
    obtain ⟨hw0, hwMax⟩ := hw.2.2 p hpP
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hpX.le,
      Nat.le_floor (hpEnd.trans (by linarith))⟩, sqrtLogPairWindow a p, hw0, hwMax, ?_⟩
    have hl : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hwindow : sqrtLogPairWindow a p / Real.log p = a * Real.sqrt p := by
      unfold sqrtLogPairWindow
      field_simp
    rw [fermatShortCountError, hwindow]
    calc
      _ ≤ δ * Real.sqrt X / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hL
      _ ≤ δ * Real.sqrt p := by
        rw [div_one]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpX.le) hδ.le
      _ ≤ _ := hpBad.le
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ X by linarith) (by norm_num)) hA.le

/-- The same short source gives the one-sided deficits at fixed multiples
of the square-root length used for subcritical ranks in (1.5). -/
theorem shortPrimeDeficitCount_of_restartShortCount {ν : ℝ}
    (hν : 0 < ν) (hshort : FermatRestartShortCount ν) : ShortPrimeDeficitCount := by
  intro H δ ε hH hδ hε
  obtain ⟨A, hA, h⟩ := eventually_card_fixedShortDiscrepancyStarts_le_of_restartShortCount hν hshort
    (H := H) hδ hε
  refine ⟨A, hA, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hX hX2 hL
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hX
  intro n hn
  obtain ⟨hnI, y, hy0, hy, hdef⟩ := mem_filter.mp hn
  have hnX := (Nat.floor_lt (show 0 ≤ X by linarith)).1 (mem_Ioc.mp hnI).1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hnX.le, (mem_Ioc.mp hnI).2⟩,
    y, hy0, hy.trans ?_, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (show 0 ≤ H * Real.sqrt X by positivity)
  · unfold fermatShortCountError
    calc
      _ ≤ y / Real.log n - (primeSuccessorCount n y : ℝ) := by linarith
      _ ≤ _ := by rw [abs_sub_comm]; exact le_abs_self _

/-- Equation (1.12) uses the same short prime-count estimate as the
simultaneous restart theorem. -/
theorem unorderedDyadicPrimePairAsymptotic_of_restartShortCount {ν : ℝ}
    (hν : 0 < ν) (hshort : FermatRestartShortCount ν) :
    Tendsto (fun X =>
      (((hitUnorderedDyadicPrimePairs X).card : ℝ) / (unorderedDyadicPrimePairs X).card) /
        (Real.log X / Real.sqrt X))
      atTop (𝓝 ((4 * cStar / 3) * ((2 : ℝ) ^ (3 / 2 : ℝ) - 1))) :=
  unorderedDyadicPrimePairAsymptotic_of_exceptional (sqrtLogPrimeExceptionalInput_of_restartShortCount hν hshort)

/-- The unconditional-range mean and moments of (1.5) follow from
(3.3), the endpoint continuous estimate (3.5), and pointwise prime supply. -/
theorem eventually_subcritical_mean_and_moments_le_of_shared_inputs {ν : ℝ}
    (hν : 0 < ν) (hshort : FermatRestartShortCount ν)
    (hlong : EndpointPsiDeficitMeasure) (hsupply : StepLadderPrimeSupply)
    (κ ε : ℝ) (hκ : 0 < κ) (hκ' : κ < 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (rank : ℕ → ℕ) (K : ℝ),
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ (rank i : ℝ) ≤ K ∧
        (rank i : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) →
      (1 ≤ fermatRankMean X rank ∧ fermatRankMean X rank ≤ 1 + C * K * X ^ (-11173 / 14012 + ε)) ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ fermatEndpointMomentOrder →
        fermatRankExcessMean X r rank ≤ C * K * X ^ (-11173 / 14012 + ε) :=
  eventually_subcritical_mean_and_moments_le_real_cap (shortPrimeDeficitCount_of_restartShortCount hν hshort)
    (endpointMomentPrimeDeficitCount_of_psi hlong) hsupply κ ε hκ hκ' hε

end FermatRank
