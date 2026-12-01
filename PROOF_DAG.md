# Fermat Prime Ranks (Release 1): Proof Progress

Manuscript: [Zenodo 10.5281/zenodo.24682604](https://doi.org/10.5281/zenodo.24682604) (v1.0, `7e837f68`) and `hensel-digit-factoring/DRAFT.md` (`63908fb`).
Scope: **Release 1 formalizes Theorem 2 (the title theorem) only** (3 declarations in `comparator.json`). All other theorems, corollaries, and appendices are excluded from Release 1.

## Milestones

| Milestone | Status | Short comment |
| --- | --- | --- |
| P3-M0 — Contract & `Challenge.lean` freeze | Completed | `fermat-prime-rank-palomar` scaffolded on `v4.35.0` + `mathlib@56a00585` + `PNT+@2c476fa6`; `Challenge.lean` compiles with `Mathlib` only. |
| P3-M1 — Exact semiprime & prefix algebra | Completed | Unconditional `(1.1)`, `(1.2)`, `(1.11)`, and `(5.1)` proved (`Root 1`) with standard axioms only. |
| P3-M2 — Ordinal cohort transfer & `MediumPNT` mass | Completed | `2K` cohort-transfer (`P3-T4`) and `MediumPNT` `π - li` + uniform interval/cohort-size bounds (`P3-T5`) proved with standard axioms. |
| P3-M3 — Bit-cell crossing & integral assembly | Completed | `P3-T6`, `P3-T7` (Root 2: `bitCellMissProb_asymptotic`), and `P3-T8` (Root 3: `bitCellPostWindowExcess_asymptotic`) all proved with `0` `sorry`, `0` warnings, and standard axioms only. |
| P3-M4 — Palomar verification & handoff | Completed (Mac + Colima) | Mac `lake build` + axiom audit, `audit_palomar_snapshot.py` (`0` errors, `3/3` docstrings), and Colima `palomar` Linux `aarch64` `lake comparator --paranoid` (`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, Lean default kernel: `Your solution is okay!`) all passed on `83a3c2d`. Hosted GitHub `full-rehearsal.yml` (repo currently private) and independent human review pending. |

## Tasks

| Task | Status | Short comment |
| --- | --- | --- |
| `P3-T1` Scaffold `fermat-prime-rank-palomar` & freeze `Challenge.lean` | Completed | Built cleanly (`Mathlib`-only imports, `0` definition holes). |
| `P3-T2` Prove odd-semiprime irrationality & exact step count `(1.1)`–`(1.2)` | Completed | `FermatRank/ExactStep.lean` built with `0` warnings and standard axioms. |
| `P3-T3` Prove exact prefix cutoff `q ≤ Q_ℓ(p)` `(1.11)` & ordinal `(5.1)` | Completed | `FermatRank/PrefixCutoff.lean` closes Root 1 (`fermatStep_and_prefixCutoff_iff`, standard axioms). |
| `P3-T4` Prove finite `2K` ordinal cohort-comparison lemma | Completed | `FermatRank/CohortTransfer.lean` proves `cohort_symmDiff_card_le` with standard axioms. |
| `P3-T5` Connect `MediumPNT` + partial summation for `π - li` | Completed | `FermatRank/CohortPrimeMass.lean` proves `π(⌊x⌋₊) - li(x) = O_B(x/(log x)^B)`, uniform interval `primeCount_Ico_sub_logIntegral_le`, `bitCellCohort_symmDiff_ref_le`, and `cohort_cards_lower_and_upper` (`0` warnings, standard axioms). |
| `P3-T6` Prove bit-cell coordinate crossing `t_ℓ(α)` `(1.13)` & `(5.3)` | Completed | `FermatRank/BitCellCrossing.lean` proves `dEll ∈ [1,2)`, exact crossing `gEll ℓ (tEll ℓ α) = cStar*(1+α/ℓ)`, and `|vEll ℓ α - α| ≤ 66/ℓ` (standard axioms). |
| `P3-T7` Assemble Theorem 2(2) miss law `(1.14)` (`Root 2`) | Completed | `FermatRank/MissLaw.lean` closes Root 2 (`bitCellMissProb_asymptotic`) with `0` warnings and `{propext, Classical.choice, Quot.sound}` only. |
| `P3-T8` Assemble Theorem 2(3) post-window excess `(1.15)` (`Root 3`) | Completed | `FermatRank/PostWindowExcess.lean` closes Root 3 (`bitCellPostWindowExcess_asymptotic`) with `0` `sorry`, `0` warnings, and `{propext, Classical.choice, Quot.sound}` only. |
| `P3-T9` Run Mac build, snapshot audit, Colima `comparator --paranoid` & GitHub workflows | Completed (Mac + Colima) | Mac `lake build` (`3,919` jobs, `0` warnings, standard axioms), `audit_palomar_snapshot.py` (`0` errors, `Challenge.lean` `202` lines / `10.6 KiB`, `3/3` docstrings), and Colima `palomar` Linux `aarch64` `lake comparator --config=comparator.json --paranoid --inadvisably-no-sandbox` passed all 6 kernels (`Lean paranoid`, `lean4lean` 62,699 decls, `nanoda`, `con-leche` 62,702 decls, `con-ron` 62,702 decls, Lean default kernel: `Your solution is okay!`). `.github/workflows/{renderer-guard.yml,full-rehearsal.yml}` pushed to private `shaikidris/fermat-prime-rank-palomar`; hosted `full-rehearsal.yml` awaits public visibility or runner access. |
| `P3-T10` Metadata, provenance, agent fidelity audit & `HANDOFF-ONLY` packet | Completed (local) | `formalization.yaml` (`v0.4`, Ruby YAML validated), `SOURCE_PROVENANCE.md`, and `README.md` completed; agent 5-point statement-fidelity audit recorded against Zenodo `10.5281/zenodo.24682604` (`7e837f68`) & `DRAFT.md` (`63908fb`). Independent human review & live Palomar submission remain author-gated. |

## Proof dependency hierarchy (Release 1 cone only)

```mermaid
graph BT
  S3[Semiprime parity, bit length l, W_l and critical constant c_*]
  A3[Irrationality of sqrt pq and floor-ceiling parity algebra 1.1]
  B3[Integer radicand inequality q <= Q_l p 1.11 and ordinal count 5.1]
  R3_1[Root 1: fermatStep_and_prefixCutoff_iff]
  C3[Finite 2K ordinal cohort-transfer lemma]
  D3[MediumPNT and partial summation for pi - li]
  G3[Explicit ShortIntervalPrimeGrid 5.2 hypothesis]
  E3[Bit-cell coordinate tau and smooth crossing t_l alpha 5.3]
  R3_2[Root 2: bitCellMissProb_asymptotic]
  T3[Bounded exceptional-tail scan hypothesis]
  F3[Post-prefix step formula U and integral evaluation]
  R3_3[Root 3: bitCellPostWindowExcess_asymptotic]
  S3 --> A3
  A3 --> B3
  B3 --> R3_1
  S3 --> C3
  B3 --> E3
  C3 --> R3_2
  D3 --> R3_2
  G3 --> R3_2
  E3 --> R3_2
  B3 --> F3
  E3 --> F3
  C3 --> F3
  D3 --> F3
  G3 --> F3
  T3 --> F3
  F3 --> R3_3
```
