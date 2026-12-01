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
# Shared Definitions for Fermat Prime-Rank Formalization (Release 1)

These definitions match `Challenge.lean` verbatim so `Solution.lean` satisfies
`comparator.json` with zero definition holes (`"definition_names": []`).
-/

namespace FermatRank

noncomputable def fermatStepCount (p q : ℕ) : ℕ :=
  1 + ((p + q) / 2 - Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ))) / 2

def scanWidth (ℓ : ℕ) : ℕ :=
  (ℓ ^ 2 + 63) / 64

def prefixCutoff (ℓ p : ℕ) : ℕ :=
  let u := scanWidth ℓ + 1
  p + 2 * u + Nat.sqrt (8 * u * p - 1)

noncomputable def cStar : ℝ :=
  1 / (Real.sqrt 2 * Real.log 2)

noncomputable def rankRule (ℓ : ℕ) (α : ℝ) (p : ℕ) : ℕ :=
  ⌊cStar * (1 + α / (ℓ : ℝ)) * Real.sqrt (p : ℝ)⌋₊

noncomputable def nthPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

noncomputable def bitCellCohort (ℓ : ℕ) (α : ℝ) : Finset ℕ :=
  (Finset.range (2 ^ ℓ)).filter fun i =>
    let p := nthPrime i
    let q := nthPrime (i + rankRule ℓ α p)
    2 < p ∧ 2 ^ (ℓ - 1) ≤ p * q ∧ p * q < 2 ^ ℓ

noncomputable def refPrimeIndices (ℓ : ℕ) : Finset ℕ :=
  let Y : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2)
  (Finset.range (2 ^ ℓ)).filter fun i =>
    let p := nthPrime i
    Y / Real.sqrt 2 ≤ (p : ℝ) ∧ (p : ℝ) < Y

noncomputable def phiCell (α : ℝ) : ℝ :=
  (1 - (2 : ℝ) ^ (-α / 2)) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))

def mod64Residue (ℓ : ℕ) : ℕ :=
  (64 - ℓ ^ 2 % 64) % 64

noncomputable def dEll (ℓ : ℕ) : ℝ :=
  1 + (mod64Residue ℓ : ℝ) / 64

noncomputable def tEll (ℓ : ℕ) (α : ℝ) : ℝ :=
  (ℓ : ℝ) * (1 - Real.sqrt (1 + 64 * dEll ℓ / (ℓ : ℝ) ^ 2) / (1 + α / (ℓ : ℝ)))

noncomputable def vEll (ℓ : ℕ) (α : ℝ) : ℝ :=
  max 0 (min 1 (tEll ℓ α))

noncomputable def logIntegral (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / Real.log t

noncomputable def postWindowExcess (ℓ p q : ℕ) : ℕ :=
  if q ≤ prefixCutoff ℓ p then 0
  else ((p + q) / 2 - (Nat.ceil (Real.sqrt ((p * q : ℕ) : ℝ)) + scanWidth ℓ) + 1) / 2

noncomputable def cohortMissCount (ℓ : ℕ) (α : ℝ) : ℕ :=
  ((bitCellCohort ℓ α).filter fun i =>
    let p := nthPrime i
    let q := nthPrime (i + rankRule ℓ α p)
    ¬ (q ≤ prefixCutoff ℓ p)).card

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
