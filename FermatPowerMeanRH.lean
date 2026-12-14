module
public import FermatLogMeanRH
public import FermatPowerBrackets

@[expose] public section

/-! # The mean in (1.8) and the pointwise power-rank limit -/

namespace FermatRank
open Filter Real
open scoped Topology

/-- The endpoint β = 1/2 uses the exceptional-start argument. For larger
β the brackets hold for every prime in the starting block. -/
theorem eventually_normalizedFermatPowerRankMean_rh (h : RiemannHypothesis)
    (c β : ℝ) (hc : 0 < c) (hβ : 1/2 ≤ β) (hβ' : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |normalizedFermatPowerRankMean X c β - c ^ 2 * ((2 : ℝ) ^ (2 * β) - 1) / (32 * β)| ≤
        C / log X := by
  rcases hβ.eq_or_lt with he | hs
  · subst β
    have hm := eventually_normalizedFermatPowerRankMean_half_rh h c hc
    norm_num at hm ⊢
    exact hm
  exact eventually_normalizedFermatPowerRankMean_sub_le_of_countBrackets c β hc hs.le hβ'
    (uniformPowerRankCountBrackets_rh h c β hc hs hβ')

/-- The RH route gives the pointwise limit at every fixed β > 1/2. -/
theorem tendsto_fermatPowerRankStepCount_rh (h : RiemannHypothesis)
    (c β : ℝ) (hc : 0 < c) (hβ : 1/2 < β) (hβ' : β < 1) :
    Tendsto (fun i : ℕ => (fermatStepCount (nthPrime i)
      (nthPrime (i + fermatPowerRank c β (nthPrime i))) : ℝ) /
        ((nthPrime i : ℝ) ^ (2 * β - 1) * log (nthPrime i) ^ 2)) atTop (𝓝 (c ^ 2 / 16)) :=
  tendsto_fermatPowerRankStepCount_of_countBrackets c β hc hβ.le hβ'
    (uniformPowerRankCountBrackets_rh h c β hc hβ hβ')

end FermatRank
