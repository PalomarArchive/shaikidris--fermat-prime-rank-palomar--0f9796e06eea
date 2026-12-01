module
public import FermatRank.PrefixCutoff
public import FermatRank.MissLaw
public import FermatRank.PostWindowExcess
@[expose] public section

/-!
# Palomar Solution Module for Fermat Prime Ranks (Release 1)

All three Release-1 selected roots of Theorem 2 (`fermatStep_and_prefixCutoff_iff`,
`bitCellMissProb_asymptotic`, and `bitCellPostWindowExcess_asymptotic`) are proved
with zero `sorry` and standard Lean/Mathlib axioms only (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace FermatRank

theorem fermatStep_and_prefixCutoff_iff
    (ℓ p q : ℕ) (hℓ : 4 ≤ ℓ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q)
    (hlo : 2 ^ (ℓ - 1) ≤ p * q) (hhi : p * q < 2 ^ ℓ) :
    fermatStepCount p q = 1 + ⌊(Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ)) ^ 2 / 4⌋₊ ∧
    (∀ t : ℕ, 1 ≤ t →
      (fermatStepCount p q ≤ t ↔ (q : ℝ) < (Real.sqrt (p : ℝ) + 2 * Real.sqrt (t : ℝ)) ^ 2)) ∧
    ((Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) ≤ (p + q) / 2 ∧
      (p + q) / 2 ≤ Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth ℓ) ↔
      q ≤ prefixCutoff ℓ p) ∧
    (∀ i k : ℕ, 1 ≤ k → p = nthPrime i → q = nthPrime (i + k) →
      (q ≤ prefixCutoff ℓ p ↔ k ≤ Nat.primeCounting (prefixCutoff ℓ p) - Nat.primeCounting p)) :=
  fermatStep_and_prefixCutoff_iff_proved ℓ p q hℓ hp hq hp2 hpq hlo hhi

theorem bitCellMissProb_asymptotic
    (hGrid : ShortIntervalPrimeGrid) (A : ℕ) :
    ∃ C_A C_1 : ℝ, 0 < C_A ∧ 0 < C_1 ∧ ∀ᶠ ℓ : ℕ in Filter.atTop,
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
        let prob : ℝ := (cohortMissCount ℓ α : ℝ) / ((bitCellCohort ℓ α).card : ℝ)
        let liRatio : ℝ :=
          (logIntegral Y - logIntegral (Y * (2 : ℝ) ^ (-vEll ℓ α / 2))) /
          (logIntegral Y - logIntegral (Y / Real.sqrt 2))
        0 < (bitCellCohort ℓ α).card ∧
        |prob - liRatio| ≤ C_A / (ℓ : ℝ) ^ A ∧
        |prob - phiCell α| ≤ C_1 / (ℓ : ℝ) :=
  bitCellMissProb_asymptotic_proved hGrid A

theorem bitCellPostWindowExcess_asymptotic
    (hGrid : ShortIntervalPrimeGrid) (hTail : ExceptionalExcessTail) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in Filter.atTop,
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        let meanU : ℝ :=
          (∑ i ∈ bitCellCohort ℓ α,
            (postWindowExcess ℓ (nthPrime i) (nthPrime (i + rankRule ℓ α (nthPrime i))) : ℝ)) /
          ((bitCellCohort ℓ α).card : ℝ)
        let mainTerm : ℝ :=
          ((ℓ : ℝ) / 64) *
            ((α - 2 * (1 - (2 : ℝ) ^ (-α / 2)) / Real.log 2) /
             (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)))
        0 < (bitCellCohort ℓ α).card ∧
        |meanU - mainTerm| ≤ C :=
  bitCellPostWindowExcess_asymptotic_proved hGrid hTail

end FermatRank
