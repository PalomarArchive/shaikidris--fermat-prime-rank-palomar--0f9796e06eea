# Fermat Prime Ranks (Release 1: Theorem 2, Lean 4)

`PALOMAR-FIRST` Lean 4 formalization of Theorem 2 (the title theorem) of Idris Ali Shaik, *"Fermat’s $\lceil\ell^2/64\rceil$-wide search on $\ell$-bit semiprimes has critical prime-rank separation $\frac{\sqrt p}{\sqrt2\log 2}$ and limiting miss probability $\frac{1-2^{-\alpha/2}}{1-2^{-1/2}}$ at relative rank offset $\alpha/\ell$"* ([Zenodo 10.5281/zenodo.24682604](https://doi.org/10.5281/zenodo.24682604), v1.0; updated at `63908fb`).

## Selected Release-1 Declarations (`comparator.json`)

1. `FermatRank.fermatStep_and_prefixCutoff_iff`: Unconditional exact parity-compatible Fermat step formula (1.1), budget criterion (1.2), exact bit-cell prefix cutoff `q ≤ prefixCutoff ℓ p` (1.11), and ordinal prime-count equivalence (5.1).
2. `FermatRank.bitCellMissProb_asymptotic`: Theorem 2(2), equations (1.13)–(1.14), establishing both the logarithmic-integral ratio `+ O_A(ℓ^(-A))` and `Φ_cell(α) + O(ℓ^(-1))` on the exact `ℓ`-bit semiprime cohort `bitCellCohort ℓ α` under `ShortIntervalPrimeGrid`.
3. `FermatRank.bitCellPostWindowExcess_asymptotic`: Theorem 2(3), equation (1.15), establishing `E_ℓ[U] = (ℓ/64) ∫_0^α Φ_cell(s) ds + O(1)` under `ShortIntervalPrimeGrid` and `ExceptionalExcessTail`.

## Progress

See [PROOF_DAG.md](PROOF_DAG.md) for the milestone table, task-by-task tracker (`P3-T1`–`P3-T10`), and bottom-up proof dependency hierarchy.
