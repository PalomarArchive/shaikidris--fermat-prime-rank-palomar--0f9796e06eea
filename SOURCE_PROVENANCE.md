# Source and Dependency Provenance (`fermat-prime-rank-palomar`, Three-Theorem Release)

| Role | Repository | Commit |
| --- | --- | --- |
| Authoritative substantive Lean source | `shaikidris/fermat-prime-rank-palomar` | Branch `release-2-three-theorems` (`844` local `.lean` files) |
| Earlier verified implementation and Linux rehearsal | [Snapshot used in Linux rehearsal](https://github.com/shaikidris/fermat-prime-rank-palomar/tree/063ff94ce2bc8dbf62e41dbf21cc1d178c1ce255) | `063ff94ce2bc8dbf62e41dbf21cc1d178c1ce255` ([Run 49244406115](https://github.com/shaikidris/fermat-prime-rank-palomar/actions/runs/49244406115)) |
| Earlier manuscript editions | [Zenodo v1.0](https://doi.org/10.5281/zenodo.24682604) and [Zenodo v1.1](https://doi.org/10.5281/zenodo.24746881) | Earlier editions predating the 12 December small-rank moment strengthening |
| Strengthened manuscript | Author's manuscript of 12 December 2026, Theorems 1–3 | `6624f372cfc1ef15c0be18c6ee6f51a82fe94763` (SHA-256 `2beabe3d170435be6f5f91b4d1aa74dd028fde5c29dea52999804198998a621c`) |
| Trusted Challenge dependency | `leanprover-community/mathlib4` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Solution analytic dependency | `AlexKontorovich/PrimeNumberTheoremAnd` | `2c476fa6441c607096d93c8fc7ac0a227a655dae` |
| Solution critical-line dependency (module port) | `shaikidris/grh-compact-module` (port of `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0) | `64fc79cabad35b89e913a49e1a8de11bb5ed5766` |

- All `49` shared definitions used in the three theorem statements are consolidated verbatim in `FermatRank/Definitions.lean` in the exact order of `Challenge.lean` so `lake comparator` verifies byte-identical `ConstantInfo` terms with `"definition_names": []`.
- Non-inherited supporting manifest entries (`PrimeCert`, `leancert`, `checkdecls`, `LeanArchitect`) are pinned in `lake-manifest.json` alongside `PrimeNumberTheoremAnd` and `GRH`.
- `SubmissionAudit.lean` is a separate local target for checking axioms and proof dependencies; it is not imported by `Challenge.lean` or `Solution.lean`.
