module
public import FermatRHSupply
public import FermatPsiShortCountRH
public import FermatMovingWindowFractions

@[expose] public section

/-!
# Fermat prime-rank estimates from ordinary RH

The common-height truncation, moment convolution and gap counting
are applied to the same prime starts and the same coefficient band.
There is no assumption on the rank distribution.
-/

namespace FermatRank

open Filter Finset MeasureTheory
open scoped Classical Topology

theorem eventually_fermatMovingBadWindows_measure_add_ncard_le_rh (h : RiemannHypothesis) {ν ε : ℝ}
    (hν : 0 < ν) (hν' : ν < 1/3) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, 0 ≤ H → H ≤ X →
      (volume (fermatMovingBadWindows X H (fermatPredictionCap ν X))).toReal +
        ({z : ℤ | (z : ℝ) ∈ fermatMovingBadWindows X H (fermatPredictionCap ν X)}).ncard
        ≤ C * X^(9845/14012-1/2+ε) * (H+Real.sqrt X) :=
  eventually_fermatMovingBadWindows_measure_add_ncard_le hν hν' hε
    (fermatRestartShortCount_of_RH hν hν' h)

theorem tendsto_fermatMovingBadWindowFractions_rh (h : RiemannHypothesis) {ν γ : ℝ}
    (hν : 0 < ν) (hν' : ν < 1/3) (hγ : 0 ≤ γ)
    (hγ' : γ < 3/2-9845/14012) :
    Tendsto (fun X : ℝ => (volume (fermatMovingBadWindows X (X^γ) (fermatPredictionCap ν X))).toReal / X)
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ => ((fermatMovingBadIntegerWindows X (X^γ) (fermatPredictionCap ν X)).card : ℝ) /
      (Icc ⌈X⌉₊ ⌊2*X⌋₊).card) atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ => ((fermatMovingBadPrimeOrigins X (X^γ) (fermatPredictionCap ν X)).card : ℝ) /
      (primeStartIndices X).card) atTop (𝓝 0) :=
  tendsto_fermatMovingBadWindowFractions hν hν' hγ hγ'
    (fermatRestartShortCount_of_RH hν hν' h)

theorem eventually_fermatRestartMoment_le_rh (h : RiemannHypothesis) (ν ε : ℝ) (hν : 0 < ν) (hν' : ν < 1/3) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ r : ℝ, 1 ≤ r → r ≤ fermatEndpointMomentOrder →
      fermatRestartMoment X (fermatPredictionCap ν X) r ≤ C * X ^ (-4167/14012 + ε) :=
  eventually_fermatRestartMoment_le_of_psi ν ε hν hν' hε (fermatRestartShortCount_of_RH hν hν' h)
    (endpointPsiDeficitMeasure_rh h) (stepLadderPrimeSupply_rh h)

theorem eventually_subcritical_mean_and_moments_le_rh (h : RiemannHypothesis)
    (κ ε : ℝ) (hκ : 0 < κ) (hκ' : κ < 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (rank : ℕ → ℕ) (K : ℝ),
      (∀ i ∈ primeStartIndices X, 1 ≤ rank i ∧ (rank i : ℝ) ≤ K ∧
        (rank i : ℝ) ≤ (4 - κ) * Real.sqrt (nthPrime i : ℝ) / Real.log (nthPrime i : ℝ)) →
      (1 ≤ fermatRankMean X rank ∧ fermatRankMean X rank ≤ 1 + C * K * X ^ (-11173 / 14012 + ε)) ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ fermatEndpointMomentOrder →
        fermatRankExcessMean X r rank ≤ C * K * X ^ (-11173 / 14012 + ε) :=
  eventually_subcritical_mean_and_moments_le_of_shared_inputs (ν := 1/4) (by norm_num)
    (fermatRestartShortCount_of_RH (by norm_num) (by norm_num) h)
    (endpointPsiDeficitMeasure_rh h) (stepLadderPrimeSupply_rh h) κ ε hκ hκ' hε

theorem unorderedDyadicPrimePairAsymptotic_rh (h : RiemannHypothesis) :
    Tendsto (fun X =>
      (((hitUnorderedDyadicPrimePairs X).card : ℝ) / (unorderedDyadicPrimePairs X).card) /
        (Real.log X / Real.sqrt X))
      atTop (𝓝 ((4 * cStar / 3) * ((2 : ℝ) ^ (3 / 2 : ℝ) - 1))) :=
  unorderedDyadicPrimePairAsymptotic_of_restartShortCount (ν := 1/4) (by norm_num)
    (fermatRestartShortCount_of_RH (by norm_num) (by norm_num) h)

end FermatRank
