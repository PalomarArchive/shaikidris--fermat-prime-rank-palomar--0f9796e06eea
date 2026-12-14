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

1. `FermatRank.theorem_1_prime_rank_spectrum`: untruncated mean work and `r`-th excess
   moments across subcritical ranks (`0 < κ < 4`, `1 ≤ r ≤ r₀ = 686463397 / 553137712`,
   equation `(1.5)`, including an explicit `RiemannHypothesis →` mean-work clause for
   `r = 1`), two-gap small-rank moments (`1 ≤ r`, equation `(1.5a)`) through
   `K ≤ X^(1/20)` and bounded-rank mean excess, discrete step-ladder ranks `(1.6)`,
   and logarithmic and power-rank regimes `(1.7)`–`(1.8)`.
2. `FermatRank.theorem_2_bit_cell_phase_transition`: exact step count `(1.1)`, budget
   equivalence `(1.2)`, prefix cutoff `Q_ℓ(p)` `(1.11)`, and ordinal characterization
   `(5.1)` for odd semiprimes `2 < p < q` of `ℓ ≥ 4` bits; unordered dyadic prime-pair
   coverage `(1.12)`; mod-64 quantization of `t_ℓ(α)` for `ℓ ≥ 1` and `0 ≤ α ≤ 1` `(1.13)`;
   uniform `li`-ratio and `Φ_cell(α)` miss-probability laws on `0 ≤ α ≤ 1` together with
   critical (`α = 0`) and fixed-coefficient opposite-phase decay `(1.14)`; the
   post-Theorem-2 Corollary on moving-coefficient (`32 d_ℓ / ℓ`) asymptotics and
   exact-critical (`α_*`) superpolynomial decay; and post-window mean excess (within an
   additive `O(1)` error of its linear-in-`ℓ` main term uniformly on `0 ≤ α ≤ 1`, with
   exponential decay at `α = 0`, equation `(1.15)`).
3. `FermatRank.theorem_3_simultaneous_prediction_and_restart`: simultaneous midpoint
   prediction on moving windows (`0 < ν < 1/3`, `0 ≤ H ≤ X`, and vanishing bad fractions
   for `0 ≤ γ < 11173 / 14012`, equation `(1.16)`) together with worst-case restart
   `r`-th moments (`1 ≤ r ≤ r₀ = 686463397 / 553137712`), admissible adaptive mean total,
   and simultaneous Markov tails (`1 ≤ u`, equation `(1.17)`).

All primes are zero-indexed (`nthPrime 0 = 2`); `Challenge.lean` imports `Mathlib` only.
-/

@[expose] public section

namespace FermatRank
open Finset Filter Real MeasureTheory
open scoped Topology Classical ENNReal

/-- Parity-compatible Fermat center tests from `⌈√(pq)⌉` through `(p + q) / 2` inclusive;
exact for odd semiprimes `2 < p < q` (where `(p + q) / 2` is exact and at least `⌈√(pq)⌉`). -/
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

/-- Excess Fermat tests `T(p_i, p_{i+k}) - 1` beyond the initial center test. -/
noncomputable def fermatRankExcess (i k : ℕ) : ℕ := fermatStepCount (nthPrime i) (nthPrime (i + k)) - 1
/-- Average `r`-th moment of excess tests `(T(p_i, p_{i + rank i}) - 1)^r` over `i ∈ primeStartIndices X`. -/
noncomputable def fermatRankExcessMean (X r : ℝ) (rank : ℕ → ℕ) : ℝ :=
  (∑ i ∈ primeStartIndices X, (fermatRankExcess i (rank i) : ℝ) ^ r) / (primeStartIndices X).card
/-- Fermat step count `T(p_i, p_{i+k})` at prime index `i` and rank offset `k`. -/
noncomputable def fermatStepsAtRank (i k : ℕ) : ℕ := fermatStepCount (nthPrime i) (nthPrime (i + k))
/-- Average Fermat step count `T(p_i, p_{i + rank i})` over `i ∈ primeStartIndices X`. -/
noncomputable def fermatRankMean (X : ℝ) (rank : ℕ → ℕ) : ℝ :=
  (∑ i ∈ primeStartIndices X, (fermatStepsAtRank i (rank i) : ℝ)) / (primeStartIndices X).card
/-- Logarithmic rank rule `⌊c √p (log p)^(-γ)⌋₊`. -/
noncomputable def fermatLogRank (c γ : ℝ) (p : ℕ) : ℕ := ⌊c * Real.sqrt (p : ℝ) * Real.log (p : ℝ) ^ (-γ)⌋₊
/-- Power rank rule `⌊c p^β⌋₊`. -/
noncomputable def fermatPowerRank (c β : ℝ) (p : ℕ) : ℕ := ⌊c * (p : ℝ) ^ β⌋₊
/-- Mean Fermat step count at rank `⌊c p_i^β⌋₊` over `i ∈ primeStartIndices X`, normalized by `X^(2β - 1) (log X)²`. -/
noncomputable def normalizedFermatPowerRankMean (X c β : ℝ) : ℝ :=
  (∑ i ∈ primeStartIndices X, (fermatStepCount (nthPrime i) (nthPrime (i + fermatPowerRank c β (nthPrime i))) : ℝ)) /
    (X ^ (2 * β - 1) * Real.log X ^ 2 * (primeStartIndices X).card)

/-- Finite set of primes in `(X, 2X]`. -/
noncomputable def dyadicPrimeValues (X : ℝ) : Finset ℕ := (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime
/-- Finite set of unordered pairs `{p, q}` of distinct primes in `(X, 2X]`. -/
noncomputable def unorderedDyadicPrimePairs (X : ℝ) : Finset (Finset ℕ) := (dyadicPrimeValues X).powersetCard 2
/-- Binary bit length `⌊log₂(pq)⌋₊ + 1` of the product `p * q`. -/
def fermatPairBits (p q : ℕ) : ℕ := Nat.log 2 (p * q) + 1
/-- Predicate that the Fermat midpoint `(p + q) / 2` lies inside the prefix window `[⌈√(pq)⌉, ⌈√(pq)⌉ + W_ℓ]`, where `ℓ = fermatPairBits p q`. -/
def fermatPairPrefixHit (p q : ℕ) : Prop :=
  Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) ≤ (p + q) / 2 ∧
    (p + q) / 2 ≤ Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth (fermatPairBits p q)
/-- Unordered dyadic prime pairs `{p, q}` in `(X, 2X]` (with `p < q`) hit by the prefix window. -/
noncomputable def hitUnorderedDyadicPrimePairs (X : ℝ) : Finset (Finset ℕ) := by
  classical
  exact (unorderedDyadicPrimePairs X).filter fun pair => ∃ p ∈ pair, ∃ q ∈ pair, p < q ∧ fermatPairPrefixHit p q

/-- Required parity `a mod 2` of the Fermat center `a = (p + q) / 2` for an odd semiprime `N = pq` (`1` if `N ≡ 1 mod 4`, else `0`). -/
def fermatCenterParity (N : ℕ) : ℕ := if N % 4 = 1 then 1 else 0
/-- Nearest integer to `z` of parity `fermatCenterParity N`, taking the larger integer at equidistant opposite-parity integer ties (`z ≡ 1 - fermatCenterParity N (mod 2)`). -/
noncomputable def roundFermatCenter (N : ℕ) (z : ℝ) : ℤ := (fermatCenterParity N : ℤ) + 2 * ⌊(z - fermatCenterParity N + 1) / 2⌋
/-- Real midpoint prediction `√N + c² (log N)² / 32` for rank coefficient `c`. -/
noncomputable def fermatPredictedCenter (N : ℕ) (c : ℝ) : ℝ := Real.sqrt (N : ℝ) + c ^ 2 * Real.log (N : ℝ) ^ 2 / 32
/-- Rank offset `⌊c √p_i⌋₊` associated with starting prime `p_i` and coefficient `c`. -/
noncomputable def fermatPredictionRank (i : ℕ) (c : ℝ) : ℕ := ⌊c * Real.sqrt (nthPrime i : ℝ)⌋₊
/-- Predicate that `roundFermatCenter` recovers the exact midpoint `(p_i + q) / 2` in one test at rank `⌊c √p_i⌋₊`. -/
def fermatPredictionHit (i : ℕ) (c : ℝ) : Prop :=
  let p := nthPrime i; let q := nthPrime (i + fermatPredictionRank i c)
  roundFermatCenter (p * q) (fermatPredictedCenter (p * q) c) = ((p + q) / 2 : ℕ)
/-- Restart cost `B(i, c)`: `0` on a single-center prediction hit, otherwise the full untruncated Fermat step count `T(p_i, q)`. -/
noncomputable def fermatRestartCost (i : ℕ) (c : ℝ) : ℕ :=
  if fermatPredictionHit i c then 0 else fermatStepsAtRank i (fermatPredictionRank i c)
/-- Admissibility of a coefficient `c` at prime index `i` under cap `S`: `0 < c ≤ S` and positive rank `1 ≤ ⌊c √p_i⌋₊`. -/
def fermatRestartAdmissible (S : ℝ) (i : ℕ) (c : ℝ) : Prop := 0 < c ∧ c ≤ S ∧ 1 ≤ fermatPredictionRank i c
/-- Set of restart costs `{0} ∪ {B(i, c) : c admissible}` at prime index `i`; finite and bounded because `⌊c √p_i⌋₊ ≤ ⌊S √p_i⌋₊`. -/
def fermatRestartCosts (S : ℝ) (i : ℕ) : Set ℕ :=
  insert 0 {b : ℕ | ∃ c : ℝ, fermatRestartAdmissible S i c ∧ fermatRestartCost i c = b}
/-- Worst-case restart cost `sSup (fermatRestartCosts S i)` over admissible `c ≤ S` (maximum of a finite nonempty set; `0` if no `c` is admissible). -/
noncomputable def fermatRestartMax (S : ℝ) (i : ℕ) : ℕ := sSup (fermatRestartCosts S i)
/-- Subexponential coefficient cap `S = exp((log X)^ν)` in Theorem 3. -/
noncomputable def fermatPredictionCap (ν X : ℝ) : ℝ := Real.exp (Real.log X ^ ν)
/-- Mean `r`-th moment of the worst-case restart cost `fermatRestartMax S i` over `i ∈ primeStartIndices X`. -/
noncomputable def fermatRestartMoment (X S r : ℝ) : ℝ :=
  (∑ i ∈ primeStartIndices X, (fermatRestartMax S i : ℝ) ^ r) / (primeStartIndices X).card
/-- Closed moment endpoint `r₀ = 686463397 / 553137712` in equations (1.5) and (1.17). -/
noncomputable def fermatEndpointMomentOrder : ℝ := 686463397 / 553137712
/-- Primes `p ∈ (⌊X⌋₊, ⌊3X⌋₊]` failing single-center prediction for some admissible `c ≤ S`; the range covers `(x, x + H]` for all `x ∈ [X, 2X]` and `0 ≤ H ≤ X`. -/
noncomputable def fermatMovingBadPrimeStarts (X S : ℝ) : Finset ℕ :=
  (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter fun p => ∃ i : ℕ, nthPrime i = p ∧ ∃ c : ℝ, fermatRestartAdmissible S i c ∧ ¬fermatPredictionHit i c
/-- Moving-window origins `x ∈ [X, 2X]` whose interval `(x, x + H]` contains at least one bad prime start in `fermatMovingBadPrimeStarts X S`. -/
def fermatMovingBadWindows (X H S : ℝ) : Set ℝ :=
  {x ∈ Set.Icc X (2 * X) | ∃ p ∈ fermatMovingBadPrimeStarts X S, x < (p : ℝ) ∧ (p : ℝ) ≤ x + H}
/-- Integer origins `n ∈ [⌈X⌉₊, ⌊2X⌋₊]` belonging to `fermatMovingBadWindows X H S`. -/
noncomputable def fermatMovingBadIntegerWindows (X H S : ℝ) : Finset ℕ :=
  (Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter fun n : ℕ => (n : ℝ) ∈ fermatMovingBadWindows X H S
/-- Prime start indices `i ∈ primeStartIndices X` whose prime `p_i` lies in `fermatMovingBadWindows X H S`. -/
noncomputable def fermatMovingBadPrimeOrigins (X H S : ℝ) : Finset ℕ :=
  (primeStartIndices X).filter fun i => (nthPrime i : ℝ) ∈ fermatMovingBadWindows X H S

/-- Mod-64 rounding remainder `(-ℓ²) mod 64 ∈ {0, …, 63}` controlling `W_ℓ - ℓ²/64`. -/
def mod64Residue (ℓ : ℕ) : ℕ := (64 - ℓ ^ 2 % 64) % 64
/-- Quantized shift `d_ℓ = 1 + ((-ℓ²) mod 64) / 64` appearing in `u_ℓ = W_ℓ + 1 = ℓ²/64 + d_ℓ`. -/
noncomputable def dEll (ℓ : ℕ) : ℝ := 1 + (mod64Residue ℓ : ℝ) / 64
/-- Exact bit-cell boundary offset `t_ℓ(α) = ℓ (1 - √(1 + 64 d_ℓ / ℓ²) / (1 + α / ℓ))` (equation (1.13)). -/
noncomputable def tEll (ℓ : ℕ) (α : ℝ) : ℝ :=
  (ℓ : ℝ) * (1 - Real.sqrt (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2) / (1 + α / (ℓ : ℝ)))
/-- Bit-cell square-root scale `Y_ℓ = 2^(ℓ / 2)`. -/
noncomputable def fermatBitScale (ℓ : ℕ) : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
/-- Bit-cell rank rule `⌊c_* (1 + α / ℓ) √p⌋₊` at relative rank offset `α / ℓ`. -/
noncomputable def rankRule (ℓ : ℕ) (α : ℝ) (p : ℕ) : ℕ := ⌊cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ)⌋₊
/-- Odd prime indices `i` yielding an `ℓ`-bit product `2^(ℓ - 1) ≤ p_i p_{i + k} < 2^ℓ` under `rankRule ℓ α`; `range (2^ℓ)` contains every valid `i` since `i < p_i < p_i q`. -/
noncomputable def bitCellCohort (ℓ : ℕ) (α : ℝ) : Finset ℕ :=
  (Finset.range (2 ^ ℓ)).filter fun i =>
    let p := nthPrime i; let q := nthPrime (i + rankRule ℓ α p)
    2 < p ∧ 2 ^ (ℓ - 1) ≤ p * q ∧ p * q < 2 ^ ℓ
/-- Number of cohort indices `i ∈ bitCellCohort ℓ α` whose partner exceeds `prefixCutoff ℓ p_i`. -/
noncomputable def cohortMissCount (ℓ : ℕ) (α : ℝ) : ℕ :=
  ((bitCellCohort ℓ α).filter fun i =>
    let p := nthPrime i; let q := nthPrime (i + rankRule ℓ α p)
    ¬ (q ≤ prefixCutoff ℓ p)).card
/-- Offset logarithmic integral `∫_2^x dt / log t` (differences match the standard logarithmic integral). -/
noncomputable def logIntegral (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t
/-- Clamped transition coordinate `v_ℓ(α) = max(0, min(1, t_ℓ(α)))` in the `li`-ratio law (1.14). -/
noncomputable def vEll (ℓ : ℕ) (α : ℝ) : ℝ := max 0 (min 1 (tEll ℓ α))
/-- Limiting miss probability `Φ_cell(α) = (1 - 2^(-α/2)) / (1 - 2^(-1/2))` for `0 ≤ α ≤ 1` (equation (1.14)). -/
noncomputable def phiCell (α : ℝ) : ℝ := (1 - (2 : ℝ) ^ (-α / 2)) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))
/-- Moving critical offset `α_ℓ = 32 d_ℓ / ℓ` in the post-Theorem-2 Corollary. -/
noncomputable def movingAlpha (ℓ : ℕ) : ℝ := 32 * dEll ℓ / (ℓ : ℝ)
/-- Exact critical offset `α_* = ℓ (√(1 + 64 d_ℓ / ℓ²) - 1)` making `t_ℓ(α_*) = 0`. -/
noncomputable def exactCriticalAlpha (ℓ : ℕ) : ℝ := (ℓ : ℝ) * (Real.sqrt (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2) - 1)
/-- Relative offset `α_c = (c / c_* - 1) ℓ` realizing the fixed rank coefficient `c √p`. -/
noncomputable def fermatFixedCoefficientAlpha (ℓ : ℕ) (c : ℝ) : ℝ := (c / cStar - 1) * (ℓ : ℝ)
/-- Opposite-phase count at fixed coefficient `c`: counts misses (`¬ q ≤ Q_ℓ(p)`) when `c ≤ c_*` (including `c = c_*`) and hits (`q ≤ Q_ℓ(p)`) when `c > c_*`. -/
noncomputable def fermatFixedOppositePhaseCount (ℓ : ℕ) (c : ℝ) : ℕ :=
  let α := fermatFixedCoefficientAlpha ℓ c
  ((bitCellCohort ℓ α).filter fun i =>
    let p := nthPrime i; let q := nthPrime (i + rankRule ℓ α p)
    if c ≤ cStar then ¬q ≤ prefixCutoff ℓ p else q ≤ prefixCutoff ℓ p).card
/-- Post-window excess tests `U_ℓ(p, q)`: `0` when `q ≤ prefixCutoff ℓ p`, otherwise the count `⌊((p + q)/2 - (⌈√(pq)⌉ + W_ℓ) + 1) / 2⌋` of parity-compatible centers after the window. -/
noncomputable def postWindowExcess (ℓ p q : ℕ) : ℕ :=
  if q ≤ prefixCutoff ℓ p then 0
  else ((p + q) / 2 - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth ℓ) + 1) / 2

/-- **Theorem 1 (Mean Fermat work and excess moments across the prime-rank spectrum).**
For `p_i` sampled uniformly from primes in `(X, 2X]` (all eventual bounds hold as `X → ∞`
with positive constant `C` depending on the outer fixed parameters):
1. Subcritical ranks (`0 < κ < 4`, `ε > 0`, `1 ≤ rank i ≤ min(K, (4 - κ) √p_i / log p_i)`):
   mean work satisfies `1 ≤ fermatRankMean ≤ 1 + C K X^(-11173/14012 + ε)` and, uniformly
   for `1 ≤ r ≤ r₀ = 686463397 / 553137712`, `fermatRankExcessMean X r rank ≤ C K X^(-11173/14012 + ε)`
   (equation `(1.5)`). An explicit conditional clause (`RiemannHypothesis →`) sharpens only
   the mean work (`r = 1`, for fixed `0 < κ < 4`) to `1 + C K X⁻¹ (log X)³ log log X`.
2. Small-rank moments (equation `(1.5a)`): for `1 ≤ r`, `ε > 0`, `1 ≤ K ≤ X^(1/20)`, and
   `1 ≤ rank(p_i) ≤ K`, `fermatRankExcessMean X r ≤ C (K^(2r) X^(-87/100 + ε) + K X^(-93/100 + (2r - 1)/15 + ε))`;
   for fixed `K : ℕ`, `ε > 0`, and `1 ≤ rank i ≤ K`, `fermatRankExcessMean X 1 ≤ C X^(-259/300 + ε)`;
   and for every `1 ≤ r` and eventually `K(X) ≤ X^(1/20)`, `1 ≤ rank X i ≤ K(X)`,
   `fermatRankExcessMean X r (rank X) → 0`.
3. Discrete step-ladder ranks `k(p) = ⌊c √p / log p⌋₊` (equation `(1.6)`): for `c > 0`,
   `ε > 0`, mean work lies within `C X^(-4167/14012 + ε)` of `1 + ⌊c² / 16⌋₊` when
   `⌊c² / 16⌋₊ < c² / 16`, and inside `[m - C X^(-4167/14012 + ε), m + 1 + C X^(-4167/14012 + ε)]`
   when `c² / 16 = m` (`m : ℕ`, `1 ≤ m`). For fixed `0 < κ < 4`, `ε > 0`, and any rule
   satisfying `1 ≤ rank i ≤ ⌊(4 - κ) √p_i / log p_i⌋₊`, mean work lies in
   `[1, 1 + C X^(-4167/14012 + ε)]`.
4. Logarithmic and power-rank regimes (equations `(1.7)`–`(1.8)`): for `c > 0`, `γ < 1`,
   mean work at `⌊c √p (log p)^(-γ)⌋₊` lies within `C ((log X)^(1 - 2γ) + 1)` of
   `(c² / 16) (log X)^(2 - 2γ)`; for `c > 0`, `1/2 ≤ β < 1`, `normalizedFermatPowerRankMean`
   lies within `C / log X` of `c² (2^(2β) - 1) / (32 β)`; and for `c > 0`, strict
   `1/2 < β < 1`, `T(p_i, p_{i + ⌊c p_i^β⌋₊}) / (p_i^(2β - 1) (log p_i)²) → c² / 16`. -/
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

/-- **Theorem 2 (Bit-cell phase transition, mod-64 quantization, and post-Theorem-2 Corollary).**
1. Exact characterization for `4 ≤ ℓ`, odd primes `2 < p < q` with `2^(ℓ - 1) ≤ pq < 2^ℓ`:
   step count `T(p, q) = 1 + ⌊(√q - √p)² / 4⌋₊` `(1.1)`, budget equivalence `T(p, q) ≤ t ↔ q < (√p + 2√t)²`
   for `1 ≤ t` `(1.2)`, prefix-window equivalence `(⌈√(pq)⌉ ≤ (p + q)/2 ≤ ⌈√(pq)⌉ + W_ℓ) ↔ q ≤ Q_ℓ(p)` `(1.11)`,
   and ordinal prime-counting characterization `q ≤ Q_ℓ(p) ↔ k ≤ π(Q_ℓ(p)) - π(p)` for `1 ≤ k` `(5.1)`.
2. Unordered dyadic prime pairs `(1.12)`: as `X → ∞`, the prefix-hit fraction divided by `log X / √X`
   tends to `(4 c_* / 3) (2^(3/2) - 1)`.
3. Mod-64 expansion `(1.13)`: for all `1 ≤ ℓ` and `0 ≤ α ≤ 1`,
   `|t_ℓ(α) - (α - (α² + 32 + ((-ℓ²) mod 64) / 2) / ℓ)| ≤ 2113 / ℓ²`.
4. Bit-cell miss probability `(1.14)`: for every `A : ℝ`, uniformly over `0 ≤ α ≤ 1` as `ℓ → ∞`,
   the cohort is nonempty and the miss probability lies within `C_A / ℓ^A` of the `li`-ratio and
   within `C_1 / ℓ` of `Φ_cell(α)`. For `ε > 0` as `ℓ → ∞`, the critical (`α = 0`) miss fraction
   and, for any `c > 0`, the fixed-coefficient opposite-phase fraction (misses for `c ≤ c_*`, hits
   for `c > c_*`) are each `≤ A · 2^(-(4167 / 28024 - ε) ℓ)`.
5. Post-Theorem-2 Corollary (moving and exact critical offsets): as `ℓ → ∞`, at `α_ℓ = 32 d_ℓ / ℓ`
   the miss fraction satisfies the asymptotic `(256 log 2 / (1 - 2^(-1/2))) (d_ℓ² / ℓ³) + O(ℓ⁻⁴)`,
   and at `α_* = ℓ (√(1 + 64 d_ℓ / ℓ²) - 1)` it is `≤ C / ℓ^A` for every `A : ℝ`.
6. Post-window mean excess `(1.15)`: as `ℓ → ∞`, uniformly over `0 ≤ α ≤ 1`, the cohort mean of
   `postWindowExcess` lies within an additive constant `C` of
   `(ℓ / 64) (α - 2 (1 - 2^(-α/2)) / log 2) / (1 - 2^(-1/2))` (an asymptotic for fixed `0 < α ≤ 1`,
   and `O(1)` at `α = 0`), while at `α = 0` it is `≤ A · 2^(-(4167 / 28024 - ε) ℓ)` for every `ε > 0`. -/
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

/-- **Theorem 3 (Simultaneous midpoint prediction and worst-case restart cost).**
For fixed `0 < ν < 1/3` and coefficient cap `S = exp((log X)^ν)` (all eventual bounds hold as `X → ∞`):
1. Moving-window bad set `(1.16)`: for every `ε > 0`, uniformly over `0 ≤ H ≤ X`,
   `volume(W).toReal + #{z ∈ ℤ : z ∈ W} ≤ C X^(9845 / 14012 - 1/2 + ε) (H + √X)`.
   At `H = X^γ` for any `0 ≤ γ < 3/2 - 9845 / 14012 = 11173 / 14012`, the bad fractions of
   real origins in `[X, 2X]`, integer origins in `[⌈X⌉₊, ⌊2X⌋₊]`, and prime origins in
   `primeStartIndices X` all tend to `0`.
2. Worst-case restart cost `(1.17)`: for every `ε > 0`, uniformly over `1 ≤ r ≤ r₀ = 686463397 / 553137712`,
   `fermatRestartMoment X S r ≤ C X^(-4167 / 14012 + ε)`. Every admissible coefficient assignment
   `coeff` on `P = primeStartIndices X` (`0 < coeff i ≤ S`, `1 ≤ ⌊coeff i · √p_i⌋₊`) has mean total
   tests `1 + B(i, coeff i)` in `[1, 1 + C X^(-4167 / 14012 + ε)]`, and for every `1 ≤ u`,
   the fraction of `i ∈ P` admitting an admissible `c` with `u ≤ B(i, c)` is at most
   `C X^(-4167 / 14012 + ε) u^(-r₀)`. -/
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
