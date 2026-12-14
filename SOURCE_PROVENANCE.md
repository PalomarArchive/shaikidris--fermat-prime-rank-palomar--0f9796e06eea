# Source and Dependency Provenance (`fermat-prime-rank-palomar`, Full Three-Theorem Release)

| Role | Repository | Commit / Digest |
| --- | --- | --- |
| Authoritative substantive Lean source | `shaikidris/fermat-prime-rank-palomar` | Branch `release-2-three-theorems` (`844` `.lean` files) |
| Manuscript (Zenodo v1.0) | `https://doi.org/10.5281/zenodo.24682604` | v1.0 |
| Manuscript (strengthened Dec 12 draft) | Local `hensel-digit-factoring/DRAFT.md` | `6624f372cfc1ef15c0be18c6ee6f51a82fe94763` (SHA-256 `2beabe3d170435be6f5f91b4d1aa74dd028fde5c29dea52999804198998a621c`) |
| Trusted Challenge dependency | `leanprover-community/mathlib4` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Solution analytic dependency | `AlexKontorovich/PrimeNumberTheoremAnd` | `2c476fa6441c607096d93c8fc7ac0a227a655dae` |
| Solution critical-line dependency (module port) | `shaikidris/grh-compact-module` (port of `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0) | `64fc79cabad35b89e913a49e1a8de11bb5ed5766` |

- All `49` shared definitions used in the three theorem statements are consolidated verbatim in `FermatRank/Definitions.lean` in the exact order of `Challenge.lean` so `lake comparator` verifies byte-identical `ConstantInfo` terms with `"definition_names": []`.
- `SubmissionAudit.lean` is retained as a local axiom and hygiene audit target; it is not imported by `Challenge.lean` or `Solution.lean`.
