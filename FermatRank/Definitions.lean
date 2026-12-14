module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Powerset
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Fermat factorization across the prime-rank spectrum, bit-cell transitions, and simultaneous midpoint prediction

Challenge surface for the three numbered main theorems of Idris Ali Shaik,
*Fermat's `⌈ℓ²/64⌉`-wide search on `ℓ`-bit semiprimes has critical prime-rank
separation `√p / (√2 log 2)` and limiting miss probability `(1 - 2^(-α/2)) / (1 - 2^(-1/2))`
at relative rank offset `α/ℓ`*:

1. `FermatRank.theorem_1_prime_rank_spectrum`: untruncated mean work and excess moments
   across subcritical, small-rank, discrete step-ladder, logarithmic, and power-rank regimes
   (equations (1.5), (1.5a), (1.6)–(1.8)).
2. `FermatRank.theorem_2_bit_cell_phase_transition`: exact prefix cutoff, unordered
   prime-pair coverage, mod-64 quantization, bit-cell miss probability and critical decay,
   moving/exact-critical cohorts, and post-window mean excess (equations (1.11)–(1.15)).
3. `FermatRank.theorem_3_simultaneous_prediction_and_restart`: simultaneous midpoint
   prediction on moving windows and worst-case restart moments, adaptive mean work, and
   Markov tails through `r₀ = 686463397 / 553137712` (equations (1.16)–(1.17)).
-/

@[expose] public section

namespace FermatRank
open Finset Filter Real MeasureTheory
open scoped Topology Classical ENNReal

/-- Parity-compatible Fermat center tests from `⌈√(pq)⌉` through `(p + q) / 2` inclusive. -/
noncomputable def fermatStepCount (p q : ℕ) : ℕ := 1 + ((p + q) / 2 - Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ))) / 2
/-- Bit-length scan width `W_ℓ = ⌈ℓ² / 64⌉` (equation (1.9)). -/
def scanWidth (ℓ : ℕ) : ℕ := (ℓ ^ 2 + 63) / 64
/-- Exact integer prefix cutoff `Q_ℓ(p)` for `u_ℓ = W_ℓ + 1` (equation (1.11)). -/
def prefixCutoff (ℓ p : ℕ) : ℕ := let u := scanWidth ℓ + 1; p + 2 * u + Nat.sqrt (8 * u * p - 1)
/-- Critical rank constant `c_* = 1 / (√2 log 2)` (equation (1.10)). -/
noncomputable def cStar : ℝ := 1 / (Real.sqrt 2 * Real.log 2)
/-- Zero-indexed `i`-th prime (`nthPrime 0 = 2`). -/
noncomputable def nthPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i
/-- Prime indices `i` with `p_i ∈ (X, 2X]`. -/
noncomputable def primeStartIndices (X : ℝ) : Finset ℕ := Ico (Nat.primeCounting ⌊X⌋₊) (Nat.primeCounting ⌊2 * X⌋₊)

noncomputable def fermatRankExcess (i k : ℕ) : ℕ := fermatStepCount (nthPrime i) (nthPrime (i + k)) - 1
noncomputable def fermatRankExcessMean (X r : ℝ) (rank : ℕ → ℕ) : ℝ :=
  (∑ i ∈ primeStartIndices X, (fermatRankExcess i (rank i) : ℝ) ^ r) / (primeStartIndices X).card
noncomputable def fermatStepsAtRank (i k : ℕ) : ℕ := fermatStepCount (nthPrime i) (nthPrime (i + k))
noncomputable def fermatRankMean (X : ℝ) (rank : ℕ → ℕ) : ℝ :=
  (∑ i ∈ primeStartIndices X, (fermatStepsAtRank i (rank i) : ℝ)) / (primeStartIndices X).card
noncomputable def fermatLogRank (c γ : ℝ) (p : ℕ) : ℕ := ⌊c * Real.sqrt (p : ℝ) * Real.log (p : ℝ) ^ (-γ)⌋₊
noncomputable def fermatPowerRank (c β : ℝ) (p : ℕ) : ℕ := ⌊c * (p : ℝ) ^ β⌋₊
noncomputable def normalizedFermatPowerRankMean (X c β : ℝ) : ℝ :=
  (∑ i ∈ primeStartIndices X, (fermatStepCount (nthPrime i) (nthPrime (i + fermatPowerRank c β (nthPrime i))) : ℝ)) /
    (X ^ (2 * β - 1) * Real.log X ^ 2 * (primeStartIndices X).card)

noncomputable def dyadicPrimeValues (X : ℝ) : Finset ℕ := (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime
noncomputable def unorderedDyadicPrimePairs (X : ℝ) : Finset (Finset ℕ) := (dyadicPrimeValues X).powersetCard 2
def fermatPairBits (p q : ℕ) : ℕ := Nat.log 2 (p * q) + 1
def fermatPairPrefixHit (p q : ℕ) : Prop :=
  Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) ≤ (p + q) / 2 ∧
    (p + q) / 2 ≤ Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth (fermatPairBits p q)
noncomputable def hitUnorderedDyadicPrimePairs (X : ℝ) : Finset (Finset ℕ) := by
  classical
  exact (unorderedDyadicPrimePairs X).filter fun pair => ∃ p ∈ pair, ∃ q ∈ pair, p < q ∧ fermatPairPrefixHit p q

def fermatCenterParity (N : ℕ) : ℕ := if N % 4 = 1 then 1 else 0
noncomputable def roundFermatCenter (N : ℕ) (z : ℝ) : ℤ := (fermatCenterParity N : ℤ) + 2 * ⌊(z - fermatCenterParity N + 1) / 2⌋
noncomputable def fermatPredictedCenter (N : ℕ) (c : ℝ) : ℝ := Real.sqrt (N : ℝ) + c ^ 2 * Real.log (N : ℝ) ^ 2 / 32
noncomputable def fermatPredictionRank (i : ℕ) (c : ℝ) : ℕ := ⌊c * Real.sqrt (nthPrime i : ℝ)⌋₊
def fermatPredictionHit (i : ℕ) (c : ℝ) : Prop :=
  let p := nthPrime i; let q := nthPrime (i + fermatPredictionRank i c)
  roundFermatCenter (p * q) (fermatPredictedCenter (p * q) c) = ((p + q) / 2 : ℕ)
noncomputable def fermatRestartCost (i : ℕ) (c : ℝ) : ℕ :=
  if fermatPredictionHit i c then 0 else fermatStepsAtRank i (fermatPredictionRank i c)
def fermatRestartAdmissible (S : ℝ) (i : ℕ) (c : ℝ) : Prop := 0 < c ∧ c ≤ S ∧ 1 ≤ fermatPredictionRank i c
def fermatRestartCosts (S : ℝ) (i : ℕ) : Set ℕ :=
  insert 0 {b : ℕ | ∃ c : ℝ, fermatRestartAdmissible S i c ∧ fermatRestartCost i c = b}
noncomputable def fermatRestartMax (S : ℝ) (i : ℕ) : ℕ := sSup (fermatRestartCosts S i)
noncomputable def fermatPredictionCap (ν X : ℝ) : ℝ := Real.exp (Real.log X ^ ν)
noncomputable def fermatRestartMoment (X S r : ℝ) : ℝ :=
  (∑ i ∈ primeStartIndices X, (fermatRestartMax S i : ℝ) ^ r) / (primeStartIndices X).card
/-- Closed moment endpoint `r₀ = 686463397 / 553137712` in equations (1.5) and (1.17). -/
noncomputable def fermatEndpointMomentOrder : ℝ := 686463397 / 553137712
noncomputable def fermatMovingBadPrimeStarts (X S : ℝ) : Finset ℕ :=
  (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter fun p => ∃ i : ℕ, nthPrime i = p ∧ ∃ c : ℝ, fermatRestartAdmissible S i c ∧ ¬fermatPredictionHit i c
def fermatMovingBadWindows (X H S : ℝ) : Set ℝ :=
  {x ∈ Set.Icc X (2 * X) | ∃ p ∈ fermatMovingBadPrimeStarts X S, x < (p : ℝ) ∧ (p : ℝ) ≤ x + H}
noncomputable def fermatMovingBadIntegerWindows (X H S : ℝ) : Finset ℕ :=
  (Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter fun n : ℕ => (n : ℝ) ∈ fermatMovingBadWindows X H S
noncomputable def fermatMovingBadPrimeOrigins (X H S : ℝ) : Finset ℕ :=
  (primeStartIndices X).filter fun i => (nthPrime i : ℝ) ∈ fermatMovingBadWindows X H S

def mod64Residue (ℓ : ℕ) : ℕ := (64 - ℓ ^ 2 % 64) % 64
noncomputable def dEll (ℓ : ℕ) : ℝ := 1 + (mod64Residue ℓ : ℝ) / 64
noncomputable def tEll (ℓ : ℕ) (α : ℝ) : ℝ :=
  (ℓ : ℝ) * (1 - Real.sqrt (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2) / (1 + α / (ℓ : ℝ)))
noncomputable def fermatBitScale (ℓ : ℕ) : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
noncomputable def rankRule (ℓ : ℕ) (α : ℝ) (p : ℕ) : ℕ := ⌊cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ)⌋₊
noncomputable def bitCellCohort (ℓ : ℕ) (α : ℝ) : Finset ℕ :=
  (Finset.range (2 ^ ℓ)).filter fun i =>
    let p := nthPrime i; let q := nthPrime (i + rankRule ℓ α p)
    2 < p ∧ 2 ^ (ℓ - 1) ≤ p * q ∧ p * q < 2 ^ ℓ
noncomputable def cohortMissCount (ℓ : ℕ) (α : ℝ) : ℕ :=
  ((bitCellCohort ℓ α).filter fun i =>
    let p := nthPrime i; let q := nthPrime (i + rankRule ℓ α p)
    ¬ (q ≤ prefixCutoff ℓ p)).card
noncomputable def logIntegral (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t
noncomputable def vEll (ℓ : ℕ) (α : ℝ) : ℝ := max 0 (min 1 (tEll ℓ α))
noncomputable def phiCell (α : ℝ) : ℝ := (1 - (2 : ℝ) ^ (-α / 2)) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))
noncomputable def movingAlpha (ℓ : ℕ) : ℝ := 32 * dEll ℓ / (ℓ : ℝ)
noncomputable def exactCriticalAlpha (ℓ : ℕ) : ℝ := (ℓ : ℝ) * (Real.sqrt (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2) - 1)
noncomputable def fermatFixedCoefficientAlpha (ℓ : ℕ) (c : ℝ) : ℝ := (c / cStar - 1) * (ℓ : ℝ)
noncomputable def fermatFixedOppositePhaseCount (ℓ : ℕ) (c : ℝ) : ℕ :=
  let α := fermatFixedCoefficientAlpha ℓ c
  ((bitCellCohort ℓ α).filter fun i =>
    let p := nthPrime i; let q := nthPrime (i + rankRule ℓ α p)
    if c ≤ cStar then ¬q ≤ prefixCutoff ℓ p else q ≤ prefixCutoff ℓ p).card
noncomputable def postWindowExcess (ℓ p q : ℕ) : ℕ :=
  if q ≤ prefixCutoff ℓ p then 0
  else ((p + q) / 2 - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth ℓ) + 1) / 2

end FermatRank

namespace FermatRank

noncomputable def refPrimeIndices (ℓ : ℕ) : Finset ℕ :=
  let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
  (Finset.range (2 ^ ℓ)).filter fun i =>
    let p := nthPrime i
    Y / Real.sqrt 2 ≤ (p : ℝ) ∧ (p : ℝ) < Y

def ShortIntervalPrimeGrid : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in Filter.atTop,
    let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
    let bad := (refPrimeIndices ℓ).filter fun i =>
      let p := nthPrime i
      let cCount : ℝ := ((Nat.primeCounting (prefixCutoff ℓ p) - Nat.primeCounting p : ℕ) : ℝ)
      let hLen : ℝ := ((prefixCutoff ℓ p - p : ℕ) : ℝ)
      C * Real.sqrt Y / (Real.log Y) ^ D < |cCount - hLen / Real.log (p : ℝ)|
    (bad.card : ℝ) ≤ C * ((refPrimeIndices ℓ).card : ℝ) / (ℓ : ℝ) ^ D

def ExceptionalExcessTail : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in Filter.atTop, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
    let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
    let good (i : ℕ) : Prop :=
      let p := nthPrime i
      let q := nthPrime (i + rankRule ℓ α p)
      |(q : ℝ) - (p : ℝ) - (rankRule ℓ α p : ℝ) * Real.log (p : ℝ)| ≤
        Real.sqrt Y / (ℓ : ℝ) ^ 3
    let bad := (bitCellCohort ℓ α).filter (fun i => ¬ good i)
    let badSum : ℝ := ∑ i ∈ bad,
      (postWindowExcess ℓ (nthPrime i) (nthPrime (i + rankRule ℓ α (nthPrime i))) : ℝ)
    (bad.card : ℝ) ≤ C * ((bitCellCohort ℓ α).card : ℝ) / (ℓ : ℝ) ∧
    badSum ≤ C * ((bitCellCohort ℓ α).card : ℝ)

end FermatRank
