# Fermat Prime Ranks — Palomar Release 1 (Theorem 2)

Lean 4 formalization of **Theorem 2 (the title theorem)** of:

> Idris Ali Shaik, *Fermat's $\lceil \ell^2/64 \rceil$-wide search on $\ell$-bit semiprimes has critical prime-rank separation $\frac{\sqrt p}{\sqrt 2 \log 2}$ and limiting miss probability $\frac{1 - 2^{-\alpha/2}}{1 - 2^{-1/2}}$ at relative rank offset $\alpha/\ell$*, [Zenodo 10.5281/zenodo.24682604](https://doi.org/10.5281/zenodo.24682604).

## Selected Declarations (`comparator.json`)

| Declaration | Manuscript Reference | Status |
| --- | --- | --- |
| `FermatRank.fermatStep_and_prefixCutoff_iff` | Unconditional `(1.1)`, `(1.2)`, `(1.11)`, `(5.1)` | Proved (`propext`, `Classical.choice`, `Quot.sound`) |
| `FermatRank.bitCellMissProb_asymptotic` | Theorem 2(2), `(1.13)`–`(1.14)` under `ShortIntervalPrimeGrid` | Proved (`propext`, `Classical.choice`, `Quot.sound`) |
| `FermatRank.bitCellPostWindowExcess_asymptotic` | Theorem 2(3), `(1.15)` under `ShortIntervalPrimeGrid` + `ExceptionalExcessTail` | Proved (`propext`, `Classical.choice`, `Quot.sound`) |

## Module Structure (Strict Release-1 Cone)

- `Challenge.lean` — `Mathlib`-only theorem contract (202 lines, 3 deliberate theorem `sorry`s, `0` definition holes).
- `Solution.lean` — Exports all 3 proved declarations (`0` `sorry`).
- `SubmissionAudit.lean` — Verifies `#print axioms` and rejects `Lean.ofReduceBool` and generated `._proof_` terms in compared types.
- `FermatRank/Definitions.lean` — Shared definitions matching `Challenge.lean` verbatim.
- `FermatRank/ExactStep.lean` — Odd-semiprime irrationality and exact step count `(1.1)`–`(1.2)`.
- `FermatRank/PrefixCutoff.lean` — Exact prefix cutoff `(1.11)`, ordinal equivalence `(5.1)`, and Root 1.
- `FermatRank/CohortTransfer.lean` — Finite `2K` ordinal cohort-comparison lemma.
- `FermatRank/CohortPrimeMass.lean` — `π(⌊x⌋₊) - li(x) = O_B(x / (log x)^B)` from `PrimeNumberTheoremAnd.MediumPNT`, uniform interval prime counting, and cohort-size bounds.
- `FermatRank/BitCellCrossing.lean` — Mod-64 shift `d_ℓ ∈ [1, 2)`, exact crossing `g_ℓ(t_ℓ(α)) = c_* (1 + α/ℓ)`, and `|v_ℓ(α) - α| ≤ 66/ℓ`.
- `FermatRank/MissLaw.lean` — Theorem 2(2) miss probability law (Root 2).
- `FermatRank/PostWindowExcess.lean` — Theorem 2(3) post-window excess expectation (Root 3).

## Local Verification

```bash
lake build Challenge Solution SubmissionAudit
```

- Toolchain: `leanprover/lean4:v4.35.0`, `mathlib@56a00585`, `PrimeNumberTheoremAnd@2c476fa6`.
- Local verification: `0` warnings, `0` `sorry` in `Solution` and `FermatRank/*`, `0` `Lean.ofReduceBool`, standard axioms only, and exact Lean-kernel match between `Challenge` and `Solution` on all 3 theorem types and all 18 shared definitions.
- Hosted `palomar-standard-v1` CI and independent human review remain pending until author authorization to publish.
