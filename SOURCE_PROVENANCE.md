# Source Provenance (`fermat-prime-rank-palomar`, Release 1)

## Role / Repository / Commit

| Role | Repository | Commit |
| --- | --- | --- |
| Authoritative substantive Lean source | `shaikidris/fermat-prime-rank-palomar` (local `/Users/shaiki/research/fermat-prime-rank-palomar`) | `HEAD` (self-contained substantive repository) |
| Manuscript (Zenodo v1.0) | `hensel-digit-factoring` (`https://doi.org/10.5281/zenodo.24682604`) | `7e837f68` |
| Manuscript (revised local draft) | `hensel-digit-factoring` (`DRAFT.md`) | `63908fb` |
| Mathlib dependency pin | `leanprover-community/mathlib4` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| PNT+ dependency pin | `AlexKontorovich/PrimeNumberTheoremAnd` | `2c476fa6441c607096d93c8fc7ac0a227a655dae` |

- **Manuscript:** Idris Ali Shaik, *Fermat's $\lceil \ell^2/64 \rceil$-wide search on $\ell$-bit semiprimes has critical prime-rank separation $\frac{\sqrt p}{\sqrt 2 \log 2}$ and limiting miss probability $\frac{1 - 2^{-\alpha/2}}{1 - 2^{-1/2}}$ at relative rank offset $\alpha/\ell$*.
  - Zenodo DOI: `https://doi.org/10.5281/zenodo.24682604` (version 1.0).
  - Local manuscript draft: `/Users/shaiki/research/hensel-digit-factoring/DRAFT.md`.
- **Selected Release-1 Surface (`comparator.json`):**
  1. `FermatRank.fermatStep_and_prefixCutoff_iff` — unconditional exact Fermat step count `(1.1)`, step threshold `(1.2)`, prefix cutoff `(1.11)`, and ordinal prime-count equivalence `(5.1)`.
  2. `FermatRank.bitCellMissProb_asymptotic` — Theorem 2(2), equations `(1.13)`–`(1.14)` under `ShortIntervalPrimeGrid`.
  3. `FermatRank.bitCellPostWindowExcess_asymptotic` — Theorem 2(3), equation `(1.15)` under `ShortIntervalPrimeGrid` and `ExceptionalExcessTail`.
- **Toolchain & Dependencies (`lake-manifest.json`):**
  - Lean: `leanprover/lean4:v4.35.0`
  - Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`
  - PrimeNumberTheoremAnd: `2c476fa6441c607096d93c8fc7ac0a227a655dae` (`MediumPNT` used in `FermatRank/CohortPrimeMass.lean` only; `Challenge.lean` imports `Mathlib` only)
- **Statement-Fidelity Audit (Agent check; independent human review pending):**
  1. `fermatStepCount`, `scanWidth`, `prefixCutoff`, `cStar`, `rankRule`, `bitCellCohort`, `phiCell`, `dEll`, `tEll`, `vEll`, `logIntegral`, `postWindowExcess`, `cohortMissCount` match equations `(1.1)`, `(1.10)`–`(1.15)` of `hensel-digit-factoring/DRAFT.md` literally.
  2. Explicit analytic hypotheses (`ShortIntervalPrimeGrid` and `ExceptionalExcessTail`) are stated as transparent `Prop` definitions in `Challenge.lean` (not hidden axioms) and accurately isolate the short-interval prime-grid and exceptional-tail inputs of Theorem 2(2)–(3).
  3. Zero `sorry`, zero `admit`, zero `native_decide` / `Lean.ofReduceBool`, zero custom axioms; all 3 selected roots depend only on `{propext, Classical.choice, Quot.sound}`.
  4. `Challenge.lean` (202 lines, 10.6 KiB) imports `Mathlib` only and has `"definition_names": []` in `comparator.json`.
  5. Out-of-scope results (Theorem 1, Theorem 2(1), Propositions 1–2, Theorem 3, §5.3 convexity certificate, Appendices A–B) are explicitly excluded from Release 1.
