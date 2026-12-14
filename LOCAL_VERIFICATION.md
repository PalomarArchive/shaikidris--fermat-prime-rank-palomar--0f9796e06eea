# Local Verification Record (Fermat, Theorems 1–3)

These measurements describe the local proof build preceding
[the earlier three-theorem snapshot](https://github.com/shaikidris/fermat-prime-rank-palomar/tree/063ff94ce2bc8dbf62e41dbf21cc1d178c1ce255).
The export digests below belong to that build. Each revised snapshot has its own verification evidence.

- **Date:** 2026-12-14 (macOS `arm64-apple-darwin24.6.0`, `24 GiB` RAM, Lean `v4.35.0` commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).
- **Build:** `lake build Challenge Solution SubmissionAudit` (`10,763` jobs, `EXIT=0`, `0` `sorry` in `Solution` and proof modules).
- **Axioms (`SubmissionAudit.lean`):** All three selected theorems depend strictly on `[propext, Classical.choice, Quot.sound]`; `0` `Lean.ofReduceBool`; `0` `._proof_` terms in compared theorem types.
- **Palomar source check (`PalomarSubmission@e54accd4` `source_requirements`):** `844` local `.lean` files + `794` GRH `.lean` files, `0` issues.
- The local build used a path dependency for `grh-compact-module` at `64fc79cabad35b89e913a49e1a8de11bb5ed5766`. The [hosted Linux rehearsal of `063ff94`](https://github.com/shaikidris/fermat-prime-rank-palomar/actions/runs/49244406115) passed using the corresponding Git dependency.

| Stage | Exit | Export Size | Export SHA-256 | Wall Time | Peak RSS |
| --- | --- | --- | --- | --- | --- |
| `leanexport Challenge` | `0` | `335.885 MiB` | `4b1387f3857fb4326889a0cb851b4f8f6560aea05f8285ccb5998bba1e380a14` | `21.4s` | `3.94 GiB` |
| `leanexport Solution` | `0` | `5,017.391 MiB` | `eb0cccc4f7daea45870b543b4c4fcf3abedc5b15570d15e5d1ad842b1ef2ecd3` | `396.5s` | `9.56 GiB` |
| `lake comparator` (Lean default) | `0` | — | — | `1,531.8s` | `7.19 GiB` |
| `con-ron --verified --jobs=1` | `0` | `210,073` decls | — | `303.7s` | `6.92 GiB` |
| `leanchecker-paranoid --from-export` | `0` | — | — | `1,656.3s` | `8.09 GiB` |
| `nanoda_bin` (advisory) | `0` | — | — | `505.0s` | `7.33 GiB` |
