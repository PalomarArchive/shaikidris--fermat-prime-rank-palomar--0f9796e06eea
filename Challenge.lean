module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
@[expose] public section

/-!
# Fermat’s `⌈ℓ²/64⌉`-wide search on `ℓ`-bit semiprimes (Release 1: Theorem 2)

This file freezes the Release-1 Comparator surface for Theorem 2 of Idris Ali Shaik,
*"Fermat’s `⌈ℓ²/64⌉`-wide search on `ℓ`-bit semiprimes has critical prime-rank separation
`√p / (√2 log 2)` and limiting miss probability `(1 - 2^(-α/2)) / (1 - 2^(-1/2))` at
relative rank offset `α/ℓ`"* (Zenodo 10.5281/zenodo.24682604, v1.0; updated at `63908fb`).

Selected Release-1 declarations (`comparator.json`):
1. `fermatStep_and_prefixCutoff_iff`: Unconditional exact parity-compatible Fermat step
   formula (1.1), budget criterion (1.2), exact bit-cell prefix cutoff `q ≤ Q_ℓ(p)` (1.11),
   and ordinal prime-count form (5.1).
2. `bitCellMissProb_asymptotic`: Theorem 2(2), equations (1.13)–(1.14), establishing both
   the logarithmic-integral ratio `+ O_A(ℓ^(-A))` and `Φ_cell(α) + O(ℓ^(-1))` on the exact
   `ℓ`-bit semiprime cohort `S_ℓ(α)` under `ShortIntervalPrimeGrid`.
3. `bitCellPostWindowExcess_asymptotic`: Theorem 2(3), equation (1.15), establishing the
   expected post-window excess `E_ℓ[U] = (ℓ/64) ∫_0^α Φ_cell(s) ds + O(1)` under
   `ShortIntervalPrimeGrid` and `ExceptionalExcessTail`.
-/

namespace FermatRank

/-- Exact number of parity-compatible Fermat centers tested from `⌈√(pq)⌉` through the
factor midpoint `(p + q) / 2` inclusive, for odd primes `2 < p < q`. -/
noncomputable def fermatStepCount (p q : ℕ) : ℕ :=
  1 + ((p + q) / 2 - Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ))) / 2

/-- Bit-length scan width `W_ℓ = ⌈ℓ² / 64⌉` (equation (1.9)). -/
def scanWidth (ℓ : ℕ) : ℕ :=
  (ℓ ^ 2 + 63) / 64

/-- Exact integer prefix cutoff `Q_ℓ(p) = p + 2 u_ℓ + ⌊√(8 u_ℓ p - 1)⌋` with `u_ℓ = W_ℓ + 1`
(equation (1.11)). -/
def prefixCutoff (ℓ p : ℕ) : ℕ :=
  let u := scanWidth ℓ + 1
  p + 2 * u + Nat.sqrt (8 * u * p - 1)

/-- Critical rank constant `c_* = 1 / (√2 log 2)` (equation (1.10)). -/
noncomputable def cStar : ℝ :=
  1 / (Real.sqrt 2 * Real.log 2)

/-- Prescribed prime-rank rule `k_ℓ(p) = ⌊c_* (1 + α/ℓ) √p⌋` for Theorem 2. -/
noncomputable def rankRule (ℓ : ℕ) (α : ℝ) (p : ℕ) : ℕ :=
  ⌊cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ)⌋₊

/-- The `(i + k)`-th prime (0-indexed via `Nat.nth Nat.Prime`, so `nthPrime 0 = 2`). -/
noncomputable def nthPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

/-- Exact `ℓ`-bit product cohort `S_ℓ(α)` of starting prime indices `i` with `p_i > 2` and
`2^(ℓ - 1) ≤ p_i * p_{i + k_ℓ(p_i)} < 2^ℓ`. -/
noncomputable def bitCellCohort (ℓ : ℕ) (α : ℝ) : Finset ℕ :=
  (Finset.range (2 ^ ℓ)).filter fun i =>
    let p := nthPrime i
    let q := nthPrime (i + rankRule ℓ α p)
    2 < p ∧ 2 ^ (ℓ - 1) ≤ p * q ∧ p * q < 2 ^ ℓ

/-- Reference prime-index interval `I_ℓ = {i : 2^(ℓ/2) / √2 ≤ p_i < 2^(ℓ/2)}`. -/
noncomputable def refPrimeIndices (ℓ : ℕ) : Finset ℕ :=
  let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
  (Finset.range (2 ^ ℓ)).filter fun i =>
    let p := nthPrime i
    Y / Real.sqrt 2 ≤ (p : ℝ) ∧ (p : ℝ) < Y

/-- Limiting bit-cell miss probability `Φ_cell(α) = (1 - 2^(-α/2)) / (1 - 2^(-1/2))`
(equation (1.13)). -/
noncomputable def phiCell (α : ℝ) : ℝ :=
  (1 - (2 : ℝ) ^ (-α / 2)) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))

/-- Residue `r(ℓ) = (-ℓ²) mod 64 ∈ {0, …, 63}`. -/
def mod64Residue (ℓ : ℕ) : ℕ :=
  (64 - ℓ ^ 2 % 64) % 64

/-- Quantized scan offset `d_ℓ = 1 + r(ℓ) / 64 ∈ [1, 2)`. -/
noncomputable def dEll (ℓ : ℕ) : ℝ :=
  1 + (mod64Residue ℓ : ℝ) / 64

/-- Smooth bit-cell crossing threshold `t_ℓ(α)` (equation (1.13)). -/
noncomputable def tEll (ℓ : ℕ) (α : ℝ) : ℝ :=
  (ℓ : ℝ) * (1 - Real.sqrt (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2) / (1 + α / (ℓ : ℝ)))

/-- Clamped threshold `v_ℓ(α) = max(0, min(1, t_ℓ(α)))`. -/
noncomputable def vEll (ℓ : ℕ) (α : ℝ) : ℝ :=
  max 0 (min 1 (tEll ℓ α))

/-- Logarithmic integral `li(x) = ∫_2^x dt / log t`. -/
noncomputable def logIntegral (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- Number of additional parity-compatible centers beyond `⌈√(pq)⌉ + W_ℓ` inspected through
`(p + q) / 2`, equal to `0` on a prefix hit (`q ≤ prefixCutoff ℓ p`). -/
noncomputable def postWindowExcess (ℓ p q : ℕ) : ℕ :=
  if q ≤ prefixCutoff ℓ p then 0
  else ((p + q) / 2 - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth ℓ) + 1) / 2

/-- Miss count on the exact `ℓ`-bit cohort `S_ℓ(α)`. -/
noncomputable def cohortMissCount (ℓ : ℕ) (α : ℝ) : ℕ :=
  ((bitCellCohort ℓ α).filter fun i =>
    let p := nthPrime i
    let q := nthPrime (i + rankRule ℓ α p)
    ¬ (q ≤ prefixCutoff ℓ p)).card

/-- Explicit short-interval prime-grid hypothesis (equation (5.2)) on the reference interval
`I_ℓ` for the prefix prime count `C_ℓ(p) = π(Q_ℓ(p)) - π(p)` and the rank-span grid. -/
def ShortIntervalPrimeGrid : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℕ in Filter.atTop,
    let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
    let bad := (refPrimeIndices ℓ).filter fun i =>
      let p := nthPrime i
      let cCount : ℝ := ((Nat.primeCounting (prefixCutoff ℓ p) - Nat.primeCounting p : ℕ) : ℝ)
      let hLen : ℝ := ((prefixCutoff ℓ p - p : ℕ) : ℝ)
      C * Real.sqrt Y / (Real.log Y) ^ D < |cCount - hLen / Real.log (p : ℝ)|
    (bad.card : ℝ) ≤ C * ((refPrimeIndices ℓ).card : ℝ) / (ℓ : ℝ) ^ D

/-- Explicit bounded exceptional-tail hypothesis for post-window excess on starts outside the
grid estimate in Theorem 2(3). -/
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

/-- **Release-1 Root 1 (Unconditional exact Fermat step & prefix cutoff: (1.1), (1.2), (1.11), (5.1)).**
For every integer bit length `ℓ ≥ 4` and odd primes `2 < p < q` with `2^(ℓ - 1) ≤ pq < 2^ℓ`:
1. `fermatStepCount p q = 1 + ⌊(√q - √p)² / 4⌋₊`;
2. for every `t ≥ 1`, `fermatStepCount p q ≤ t ↔ q < (√p + 2√t)²`;
3. the prefix `[⌈√(pq)⌉, ⌈√(pq)⌉ + W_ℓ]` contains `(p + q)/2` if and only if `q ≤ prefixCutoff ℓ p`;
4. if `p = nthPrime i` and `q = nthPrime (i + k)` with `k ≥ 1`, then
   `q ≤ prefixCutoff ℓ p ↔ k ≤ Nat.primeCounting (prefixCutoff ℓ p) - Nat.primeCounting p`. -/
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
      (q ≤ prefixCutoff ℓ p ↔ k ≤ Nat.primeCounting (prefixCutoff ℓ p) - Nat.primeCounting p)) := by
  sorry

/-- **Release-1 Root 2 (Theorem 2(2), equations (1.13)–(1.14)).**
Under `ShortIntervalPrimeGrid`, for every fixed `A : ℕ` there exist constants `C_A, C_1 > 0`
such that for all sufficiently large `ℓ` and every `α ∈ [0, 1]`, the exact `ℓ`-bit cohort
`bitCellCohort ℓ α` is nonempty and its miss fraction satisfies both the logarithmic-integral
ratio estimate up to `C_A / ℓ^A` and the limiting law `phiCell α` up to `C_1 / ℓ`. -/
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
        |prob - phiCell α| ≤ C_1 / (ℓ : ℝ) := by
  sorry

/-- **Release-1 Root 3 (Theorem 2(3), equation (1.15)).**
Under `ShortIntervalPrimeGrid` and `ExceptionalExcessTail`, there exists `C > 0` such that
for all sufficiently large `ℓ` and every `α ∈ [0, 1]`, the expected post-window excess
`E_ℓ[U]` on `bitCellCohort ℓ α` satisfies
`|E_ℓ[U] - (ℓ / 64) * ((α - 2 * (1 - 2^(-α/2)) / log 2) / (1 - 2^(-1/2)))| ≤ C`. -/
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
        |meanU - mainTerm| ≤ C := by
  sorry

end FermatRank
