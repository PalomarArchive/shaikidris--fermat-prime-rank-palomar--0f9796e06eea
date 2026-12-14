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

/-- **Theorem 1 (Unconditional mean Fermat work across the prime-rank spectrum).**
For `p_i` sampled uniformly from primes in `(X, 2X]`:
1. Subcritical ranks (`1 ≤ k(p) ≤ min(K, (4 - κ)√p / log p)`): mean work `1 + O(K X^(-11173/14012+ε))`
   and identical `r`-th excess moment bound through `r₀ = 686463397/553137712` (equation (1.5)),
   sharpened to `O(K X⁻¹ (log X)³ log log X)` under `RiemannHypothesis`; plus two-gap excess
   moments (1.5a) for `K ≤ X^(1/20)`, bounded-rank mean excess `O(X^(-259/300+ε))`, and vanishing
   in `r`-th mean.
2. Discrete step-ladder ranks `k(p) = ⌊c √p / log p⌋` (equation (1.6)) at nonintegral `c²/16`,
   integer boundaries `c²/16 = m`, and arbitrary below-step rules.
3. Logarithmic and power-rank continuum (equations (1.7)–(1.8)), including `β = 1/2` and the
   pointwise power-rank asymptotic for `1/2 < β < 1`. -/
theorem theorem_1_prime_rank_spectrum :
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
          ((nthPrime i : ℝ) ^ (2 * β - 1) * log (nthPrime i) ^ 2)) atTop (𝓝 (c ^ 2 / 16))) := by sorry

/-- **Theorem 2 (Unconditional bit-cell phase transition and mod-64 quantization).**
Establishes the exact integer prefix cutoff `Q_ℓ(p)` (1.11), unordered dyadic prime-pair
coverage (1.12), the mod-64 expansion of `t_ℓ(α)` (1.13), the uniform `li`-ratio and
`Φ_cell(α)` miss probability laws together with critical (`α = 0`), fixed-coefficient
opposite-phase, moving-coefficient (`α_ℓ = 32 d_ℓ / ℓ`), and exact-critical decay (1.14),
and the post-window mean excess asymptotic and critical decay (1.15). -/
theorem theorem_2_bit_cell_phase_transition :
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
      0 < C.card ∧ meanU ≤ A * (2 : ℝ) ^ (-(4167 / 28024 - ε) * (ℓ : ℝ))) := by sorry

/-- **Theorem 3 (Simultaneous midpoint prediction and mean restart cost).**
For fixed `0 < ν < 1/3` and coefficient cap `S = exp((log X)^ν)`:
1. Moving-window bad-set Lebesgue measure and integer count bound (1.16) together with
   vanishing bad fractions for real, integer, and prime origins when `0 ≤ γ < 11173 / 14012`.
2. Worst-case restart `r`-th moment `O(X^(-4167/14012+ε))` uniformly for `1 ≤ r ≤ r₀ = 686463397/553137712`
   (1.17), adaptive mean total `1 + O(X^(-4167/14012+ε))`, and simultaneous Markov tail `u^(-r₀)`. -/
theorem theorem_3_simultaneous_prediction_and_restart :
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
            bound * u ^ (-fermatEndpointMomentOrder))) := by sorry

end FermatRank
