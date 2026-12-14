# Fermat Prime Ranks — Full Three-Theorem Formalization (Lean 4)

Lean 4 formalization of **all three numbered main theorems (Theorems 1, 2, and 3)** of:

> Idris Ali Shaik, *Fermat's $\lceil \ell^2/64 \rceil$-wide search on $\ell$-bit semiprimes has critical prime-rank separation $\frac{\sqrt p}{\sqrt 2 \log 2}$ and limiting miss probability $\frac{1 - 2^{-\alpha/2}}{1 - 2^{-1/2}}$ at relative rank offset $\alpha/\ell$* ([Zenodo 10.5281/zenodo.24682604](https://doi.org/10.5281/zenodo.24682604); strengthened draft `hensel-digit-factoring/DRAFT.md`, SHA-256 `2beabe3d170435be6f5f91b4d1aa74dd028fde5c29dea52999804198998a621c`, commit `6624f372cfc1ef15c0be18c6ee6f51a82fe94763`).

## Selected Declarations (`comparator.json`)

| Declaration | Manuscript Coverage | Axioms |
| --- | --- | --- |
| `FermatRank.theorem_1_prime_rank_spectrum` | Theorem 1: subcritical mean & moments through `r₀ = 686463397/553137712` `(1.5)` (including explicit `RiemannHypothesis →` sharpening), two-gap & bounded-rank `O(X^(-259/300+ε))` moments `(1.5a)`, step-ladder `(1.6)`, logarithmic & power-rank laws `(1.7)`–`(1.8)` | `propext`, `Classical.choice`, `Quot.sound` |
| `FermatRank.theorem_2_bit_cell_phase_transition` | Theorem 2: exact step count & prefix cutoff `(1.1)`–`(1.2)`, `(1.11)`, unordered dyadic prime pairs `(1.12)`, mod-64 quantization `(1.13)`, miss-probability laws & critical/moving/exact-critical decay `(1.14)`, post-window mean excess & critical decay `(1.15)` | `propext`, `Classical.choice`, `Quot.sound` |
| `FermatRank.theorem_3_simultaneous_prediction_and_restart` | Theorem 3: moving-window bad-set measure/count bounds & vanishing fractions `(1.16)`, worst-case restart moments, adaptive mean total, and Markov tails through `r₀` `(1.17)` | `propext`, `Classical.choice`, `Quot.sound` |

## Dependencies and Proof Strategy

- **Toolchain:** `leanprover/lean4:v4.35.0` (strict Lean module mode across all `844` local files and all `794` GRH modules).
- **Challenge surface:** `Challenge.lean` (`295` lines, `21,045` bytes) imports `Mathlib` only (`"definition_names": []`, `3` deliberate theorem `sorry`s).
- **Solution dependencies:** `mathlib4@56a005855ea17e0b0958f73ec801ae140b0a1679`, `PrimeNumberTheoremAnd@2c476fa6441c607096d93c8fc7ac0a227a655dae`, and the Lean `v4.35.0` `module`-system port `shaikidris/grh-compact-module@64fc79cabad35b89e913a49e1a8de11bb5ed5766` of `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact`, Apache-2.0; Levent Alpöge's proof with Claude). Analytic short-interval prime-gap inputs are discharged via `Main.riemannHypothesis`, yielding the exact unconditional theorem statements in `Challenge.lean`.

## Local Multi-Kernel Verification (`LOCAL_VERIFICATION.md`)

On the verified local candidate build (`10,763` Lake jobs, `0` `sorry` in `Solution` and all local proof modules, `0` `source_requirements` issues):

- `leanexport Challenge`: `335.885 MiB` (SHA-256 `4b1387f3857fb4326889a0cb851b4f8f6560aea05f8285ccb5998bba1e380a14`), `21.4s`, `3.94 GiB` peak RSS.
- `leanexport Solution`: `5,017.391 MiB` (SHA-256 `eb0cccc4f7daea45870b543b4c4fcf3abedc5b15570d15e5d1ad842b1ef2ecd3`), `6m37s`, `9.56 GiB` peak RSS.
- `lake comparator` (Lean default kernel + exact statement/constant/axiom judge): `exit 0` (`Your solution is okay!`), `25m32s`, `7.19 GiB` peak RSS.
- `con-ron --verified --jobs=1`: `exit 0` (`210,073` declarations accepted), `5m04s`, `6.92 GiB` peak RSS.
- `leanchecker-paranoid --from-export`: `exit 0` (accepted), `27m36s`, `8.09 GiB` peak RSS.
- `nanoda_bin` (advisory): `exit 0` (accepted), `8m25s`, `7.33 GiB` peak RSS.

Hosted Linux `palomar-standard-v1` rehearsal (`32 GiB` RAM, `5.5 h` budget) and independent human review remain pending.
