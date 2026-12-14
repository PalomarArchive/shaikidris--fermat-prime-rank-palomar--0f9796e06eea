module
public import FermatRestartAsymptotic
public import FermatBitCriticalExcess
public import FermatBitCriticalPhase
public import FermatBitPhaseCorrection
public import FermatLogMeanRH
public import FermatMainRH
public import FermatPowerMeanRH
public import FermatRank.PrefixCutoff
public import FermatSharpMeanRH
public import FermatSmallRankLimitsRH
public import FermatStepLadderRH
public import FermatTheoremTwoExcess
public import FermatTheoremTwoScaling

@[expose] public section

namespace FermatRank
open Finset Filter Real MeasureTheory
open scoped Topology Classical ENNReal

theorem theorem_1_prime_rank_spectrum_rh (hRH : RiemannHypothesis) :
    (∀ κ ε : ℝ, 0 < κ → κ < 4 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (rank : ℕ → ℕ) (K : ℝ),
        (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ (rank i : ℝ) ≤ K ∧
          (rank i : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) →
        (1 ≤ fermatRankMean X rank ∧ fermatRankMean X rank ≤ 1 + C * K * X ^ (-11173 / 14012 + ε)) ∧
        ∀ r : ℝ, 1 ≤ r → r ≤ fermatEndpointMomentOrder →
          fermatRankExcessMean X r rank ≤ C * K * X ^ (-11173 / 14012 + ε)) ∧
    (RiemannHypothesis → ∀ κ : ℝ, 0 < κ → κ < 4 →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (rank : ℕ → ℕ) (K : ℝ),
        (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ (rank i : ℝ) ≤ K ∧
          (rank i : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) →
        1 ≤ fermatRankMean X rank ∧ fermatRankMean X rank ≤
          1 + C * K / X * (Real.log X) ^ 3 * Real.log (Real.log X)) ∧
    (∀ r ε : ℝ, 1 ≤ r → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (K : ℝ) (rank : ℕ → ℕ), 1 ≤ K → K ≤ X ^ (1 / 20 : ℝ) →
        (∀ i ∈ primeStartIndices X, 1 ≤ rank (nthPrime i) ∧ (rank (nthPrime i) : ℝ) ≤ K) →
        fermatRankExcessMean X r (fun i => rank (nthPrime i)) ≤ C *
          (K ^ (2 * r) * X ^ (-87 / 100 + ε) + K * X ^ (-93 / 100 + (2 * r - 1) / 15 + ε))) ∧
    (∀ (K : ℕ) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ rank : ℕ → ℕ,
        (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ K) →
        fermatRankExcessMean X 1 rank ≤ C * X ^ (-259 / 300 + ε)) ∧
    (∀ (r : ℝ), 1 ≤ r → ∀ (K : ℝ → ℕ) (rank : ℝ → ℕ → ℕ),
      (∀ᶠ X : ℝ in atTop, (K X : ℝ) ≤ X ^ (1 / 20 : ℝ) ∧
        ∀ i ∈ primeStartIndices X, 1 ≤ rank X i ∧ rank X i ≤ K X) →
      Tendsto (fun X => fermatRankExcessMean X r (rank X)) atTop (𝓝 0)) ∧
    (∀ c ε : ℝ, 0 < c → (⌊c ^ 2 / 16⌋₊ : ℝ) < c ^ 2 / 16 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
        |fermatRankMean X (fun i => fermatLogRank c 1 (nthPrime i)) -
          ((1 + ⌊c ^ 2 / 16⌋₊ : ℕ) : ℝ)| ≤ C * X ^ (-4167 / 14012 + ε)) ∧
    (∀ (c ε : ℝ) (m : ℕ), 0 < c → 0 < ε → 1 ≤ m → c ^ 2 / 16 = (m : ℝ) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
        (m : ℝ) - C * X ^ (-4167 / 14012 + ε) ≤
          fermatRankMean X (fun i => fermatLogRank c 1 (nthPrime i)) ∧
        fermatRankMean X (fun i => fermatLogRank c 1 (nthPrime i)) ≤
          (m : ℝ) + 1 + C * X ^ (-4167 / 14012 + ε)) ∧
    (∀ κ ε : ℝ, 0 < κ → κ < 4 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ rank : ℕ → ℕ,
        (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ rank i ≤ fermatLogRank (4 - κ) 1 (nthPrime i)) →
        1 ≤ fermatRankMean X rank ∧ fermatRankMean X rank ≤ 1 + C * X ^ (-4167 / 14012 + ε)) ∧
    (∀ c γ : ℝ, 0 < c → γ < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
        |fermatRankMean X (fun i => fermatLogRank c γ (nthPrime i)) -
          c ^ 2 / 16 * log X ^ (2 - 2 * γ)| ≤ C * (log X ^ (1 - 2 * γ) + 1)) ∧
    (∀ c β : ℝ, 0 < c → 1 / 2 ≤ β → β < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
        |normalizedFermatPowerRankMean X c β - c ^ 2 * ((2 : ℝ) ^ (2 * β) - 1) / (32 * β)| ≤
          C / log X) ∧
    (∀ c β : ℝ, 0 < c → 1 / 2 < β → β < 1 →
      Tendsto (fun i : ℕ => (fermatStepCount (nthPrime i)
        (nthPrime (i + fermatPowerRank c β (nthPrime i))) : ℝ) /
          ((nthPrime i : ℝ) ^ (2 * β - 1) * log (nthPrime i) ^ 2)) atTop (𝓝 (c ^ 2 / 16))) :=
  ⟨fun κ ε hκ hκ' hε => eventually_subcritical_mean_and_moments_le_rh hRH κ ε hκ hκ' hε,
   fun hRH' κ hκ hκ' => eventually_subcritical_mean_log_rh hRH' κ hκ hκ',
   fun r ε hr hε => fermatRankExcessMean_le_two_gap_rates_of_prime_rule_rh hRH r hr ε hε,
   fun K ε hε => eventually_boundedRank_mean_excess_le_rh hRH K ε hε,
   fun r hr K rank hrank => tendsto_smallRank_fermatRankExcessMean_rh hRH r hr K rank hrank,
   fun c ε hc hnon hε => eventually_fermatStepLadderMean_sub_le_rh hRH c ε hc hnon hε,
   fun c ε m hc hε hm hbd => eventually_fermatStepLadderMean_boundary_rh hRH c ε hc hε m hm hbd,
   fun κ ε hκ hκ' hε => eventually_fermatRankMean_subcritical_le_stepLadder_rate_rh hRH κ ε hκ hκ' hε,
   fun c γ hc hγ => eventually_fermatLogRankMean_sub_le_rh hRH c γ hc hγ,
   fun c β hc hβ hβ' => eventually_normalizedFermatPowerRankMean_rh hRH c β hc hβ hβ',
   fun c β hc hβ hβ' => tendsto_fermatPowerRankStepCount_rh hRH c β hc hβ hβ'⟩

theorem theorem_2_bit_cell_phase_transition_rh (hRH : RiemannHypothesis) :
    (∀ ℓ p q : ℕ, 4 ≤ ℓ → p.Prime → q.Prime → 2 < p → p < q →
      2 ^ (ℓ - 1) ≤ p * q → p * q < 2 ^ ℓ →
      fermatStepCount p q = 1 + ⌊(Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 4⌋₊ ∧
      (∀ t : ℕ, 1 ≤ t →
        (fermatStepCount p q ≤ t ↔ (q : ℝ) < (Real.sqrt (p : ℝ) + 2 * Real.sqrt (t : ℝ)) ^ 2)) ∧
      ((Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) ≤ (p + q) / 2 ∧
        (p + q) / 2 ≤ Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth ℓ) ↔
        q ≤ prefixCutoff ℓ p) ∧
      (∀ i k : ℕ, 1 ≤ k → p = nthPrime i → q = nthPrime (i + k) →
        (q ≤ prefixCutoff ℓ p ↔ k ≤ Nat.primeCounting (prefixCutoff ℓ p) - Nat.primeCounting p))) ∧
    Tendsto (fun X =>
      (((hitUnorderedDyadicPrimePairs X).card : ℝ) / (unorderedDyadicPrimePairs X).card) /
        (Real.log X / Real.sqrt X))
      atTop (𝓝 ((4 * cStar / 3) * ((2 : ℝ) ^ (3 / 2 : ℝ) - 1))) ∧
    (∀ (ℓ : ℕ) (α : ℝ), 1 ≤ ℓ → 0 ≤ α → α ≤ 1 →
      |tEll ℓ α - (α - (α ^ 2 + 32 + (mod64Residue ℓ : ℝ) / 2) / (ℓ : ℝ))| ≤ 2113 / (ℓ : ℝ) ^ 2) ∧
    (∀ A : ℝ, ∃ C_A C_1 : ℝ, 0 < C_A ∧ 0 < C_1 ∧ ∀ᶠ ℓ : ℕ in atTop,
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        let Y := fermatBitScale ℓ
        let prob : ℝ := (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ)
        let liRatio : ℝ :=
          (logIntegral Y - logIntegral (Y * (2 : ℝ) ^ (-vEll ℓ α / 2))) /
          (logIntegral Y - logIntegral (Y / Real.sqrt 2))
        0 < (bitCellCohort ℓ α).card ∧ |prob - liRatio| ≤ C_A / (ℓ : ℝ) ^ A ∧
        |prob - phiCell α| ≤ C_1 / (ℓ : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ ℓ : ℕ in atTop,
      0 < (bitCellCohort ℓ 0).card ∧
      (cohortMissCount ℓ 0 : ℝ) / (bitCellCohort ℓ 0).card ≤ A * (2 : ℝ) ^ (-(4167 / 28024 - ε) * (ℓ : ℝ))) ∧
    (∀ c ε : ℝ, 0 < c → 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ ℓ : ℕ in atTop,
      let C := bitCellCohort ℓ (fermatFixedCoefficientAlpha ℓ c)
      0 < C.card ∧ (fermatFixedOppositePhaseCount ℓ c : ℝ) / C.card ≤
        A * (2 : ℝ) ^ (-(4167 / 28024 - ε) * (ℓ : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      0 < (bitCellCohort ℓ (movingAlpha ℓ)).card ∧
      |(cohortMissCount ℓ (movingAlpha ℓ) : ℝ) / ((bitCellCohort ℓ (movingAlpha ℓ)).card : ℝ) -
        (256 * Real.log 2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))) * ((dEll ℓ) ^ 2 / (ℓ : ℝ) ^ 3)| ≤ C / (ℓ : ℝ) ^ 4) ∧
    (∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop,
      let α := exactCriticalAlpha ℓ
      0 < (bitCellCohort ℓ α).card ∧
      (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ) ≤ C / ((ℓ : ℝ) ^ A)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      let meanU : ℝ :=
        (∑ i ∈ bitCellCohort ℓ α,
          (postWindowExcess ℓ (nthPrime i) (nthPrime (i + rankRule ℓ α (nthPrime i))) : ℝ)) /
        ((bitCellCohort ℓ α).card : ℝ)
      let mainTerm : ℝ := ((ℓ : ℝ) / 64) *
        ((α - 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)))
      0 < (bitCellCohort ℓ α).card ∧ |meanU - mainTerm| ≤ C) ∧
    (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ ℓ : ℕ in atTop,
      let C := bitCellCohort ℓ 0
      let meanU : ℝ :=
        (∑ i ∈ C, (postWindowExcess ℓ (nthPrime i)
          (nthPrime (i + rankRule ℓ 0 (nthPrime i))) : ℝ)) / (C.card : ℝ)
      0 < C.card ∧ meanU ≤ A * (2 : ℝ) ^ (-(4167 / 28024 - ε) * (ℓ : ℝ))) :=
  ⟨fun ℓ p q hℓ hp hq hp2 hpq hlo hhi => fermatStep_and_prefixCutoff_iff_proved ℓ p q hℓ hp hq hp2 hpq hlo hhi,
   unorderedDyadicPrimePairAsymptotic_rh hRH,
   fun _ _ hℓ hα hα' => abs_tEll_sub_mod64_expansion_le hℓ hα hα',
   fun A => bitCellMissProb_asymptotic_rh hRH A,
   fun _ hε => eventually_fermatBitCriticalMissProb_le_rh hRH hε,
   fun _ _ hc hε => eventually_fermatFixedOppositePhaseProb_le_rh hRH hc hε,
   moving_bitCell_cohort_probability_rh hRH,
   fun A => exactCritical_bitCell_cohort_probability_rh hRH A,
   bitCellPostWindowExcess_asymptotic_rh hRH,
   fun _ hε => eventually_fermatBitCriticalMeanExcess_le_rh hRH hε⟩

theorem theorem_3_simultaneous_prediction_and_restart_rh (hRH : RiemannHypothesis) :
    (∀ ν ε : ℝ, 0 < ν → ν < 1 / 3 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, 0 ≤ H → H ≤ X →
        (volume (fermatMovingBadWindows X H (fermatPredictionCap ν X))).toReal +
          ({z : ℤ | (z : ℝ) ∈ fermatMovingBadWindows X H (fermatPredictionCap ν X)}).ncard
          ≤ C * X ^ (9845 / 14012 - 1 / 2 + ε) * (H + Real.sqrt X)) ∧
    (∀ ν γ : ℝ, 0 < ν → ν < 1 / 3 → 0 ≤ γ → γ < 3 / 2 - 9845 / 14012 →
      Tendsto (fun X : ℝ => (volume (fermatMovingBadWindows X (X ^ γ) (fermatPredictionCap ν X))).toReal / X)
        atTop (𝓝 0) ∧
      Tendsto (fun X : ℝ => ((fermatMovingBadIntegerWindows X (X ^ γ) (fermatPredictionCap ν X)).card : ℝ) /
        (Icc ⌈X⌉₊ ⌊2 * X⌋₊).card) atTop (𝓝 0) ∧
      Tendsto (fun X : ℝ => ((fermatMovingBadPrimeOrigins X (X ^ γ) (fermatPredictionCap ν X)).card : ℝ) /
        (primeStartIndices X).card) atTop (𝓝 0)) ∧
    (∀ ν ε : ℝ, 0 < ν → ν < 1 / 3 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ r : ℝ, 1 ≤ r → r ≤ fermatEndpointMomentOrder →
        fermatRestartMoment X (fermatPredictionCap ν X) r ≤ C * X ^ (-4167 / 14012 + ε)) ∧
    (∀ ν ε : ℝ, 0 < ν → ν < 1 / 3 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
        let P := primeStartIndices X
        let S := fermatPredictionCap ν X
        let bound := C * X ^ (-4167 / 14012 + ε)
        (∀ coeff : ℕ → ℝ, (∀ i ∈ P, fermatRestartAdmissible S i (coeff i)) →
          1 ≤ (∑ i ∈ P, (1 + (fermatRestartCost i (coeff i) : ℝ))) / P.card ∧
          (∑ i ∈ P, (1 + (fermatRestartCost i (coeff i) : ℝ))) / P.card ≤ 1 + bound) ∧
        (∀ u : ℝ, 1 ≤ u →
          ((P.filter fun i => ∃ c, fermatRestartAdmissible S i c ∧
            u ≤ (fermatRestartCost i c : ℝ)).card : ℝ) / P.card ≤
            bound * u ^ (-fermatEndpointMomentOrder))) :=
  ⟨fun _ _ hν hν' hε => eventually_fermatMovingBadWindows_measure_add_ncard_le_rh hRH hν hν' hε,
   fun _ _ hν hν' hγ hγ' => tendsto_fermatMovingBadWindowFractions_rh hRH hν hν' hγ hγ',
   fun ν ε hν hν' hε => eventually_fermatRestartMoment_le_rh hRH ν ε hν hν' hε,
   fun ν ε hν hν' hε => eventually_fermatRestartMeanTotal_and_tail_le_of_moment ν ε
     (eventually_fermatRestartMoment_le_rh hRH ν ε hν hν' hε)⟩


end FermatRank
