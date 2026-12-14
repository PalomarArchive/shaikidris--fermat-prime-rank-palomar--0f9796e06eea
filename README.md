# Fermat Prime Ranks — Three-Theorem Formalization (Lean 4)

This repository formalizes Theorems 1, 2, and 3 of Idris Ali Shaik’s strengthened
12 December 2026 manuscript, *Fermat's $\lceil \ell^2/64 \rceil$-wide search on
$\ell$-bit semiprimes has critical prime-rank separation
$\frac{\sqrt p}{\sqrt 2 \log 2}$ and limiting miss probability
$\frac{1 - 2^{-\alpha/2}}{1 - 2^{-1/2}}$ at relative rank offset $\alpha/\ell$*.
Earlier deposited editions provide publication context for the core transition
results prior to the 12 December small-rank moment strengthening.
[Earlier manuscript, Zenodo v1.1](https://doi.org/10.5281/zenodo.24746881) ·
[Zenodo v1.0](https://doi.org/10.5281/zenodo.24682604) ·
[Source provenance](SOURCE_PROVENANCE.md)

Primes are zero-indexed in Lean (`nthPrime 0 = 2`, vs $p_1 = 2$ in the
manuscript); `primeStartIndices X` selects indices $i$ with $p_i \in (X, 2X]$,
leaving all rank offsets $i + k$ and block averages invariant. Write
$c_* = (\sqrt 2 \log 2)^{-1}$, $W_\ell = \lceil \ell^2/64 \rceil$,
$d_\ell = 1 + ((-\ell^2) \bmod 64)/64$, and
$r_0 = 686463397 / 553137712$. All eventual statements hold for sufficiently
large $X$ (or $\ell$) with positive constants depending on the outer fixed
parameters.

## Selected declarations (`comparator.json`)

The three declarations below are selected by [`comparator.json`](comparator.json)
(`"definition_names": []`). Their statements live in [`Challenge.lean`](Challenge.lean)
and their proofs are exported by [`Solution.lean`](Solution.lean).

### Theorem 1 — Mean Fermat work and excess moments across the prime-rank spectrum

`FermatRank.theorem_1_prime_rank_spectrum` covers eleven clauses over
`p_i ∈ (X, 2X]`:

- **Subcritical ranks `(1.5)`:** For fixed $0 < \kappa < 4$ and $\varepsilon > 0$,
  any rank rule with $1 \le k(i) \le \min(K, (4 - \kappa)\sqrt{p_i}/\log p_i)$
  has mean work in $[1, 1 + C K X^{-11173/14012 + \varepsilon}]$ and, uniformly
  over $1 \le r \le r_0$, $r$-th excess moment at most
  $C K X^{-11173/14012 + \varepsilon}$. An explicit conditional clause
  (`RiemannHypothesis →`) sharpens **only the mean work ($r = 1$)** for fixed
  $0 < \kappa < 4$ to $1 + C K X^{-1}(\log X)^3 \log\log X$.
- **Small-rank moments `(1.5a)`:** For $1 \le r$, $\varepsilon > 0$,
  $1 \le K \le X^{1/20}$, and $1 \le k(p_i) \le K$, the $r$-th excess moment is
  at most $C(K^{2r} X^{-87/100 + \varepsilon} + K X^{-93/100 + (2r - 1)/15 + \varepsilon})$.
  For fixed $K \in \mathbb{N}$, $\varepsilon > 0$, and $1 \le k(i) \le K$, the
  mean excess ($r = 1$) is at most $C(K, \varepsilon) X^{-259/300 + \varepsilon}$.
  For every $1 \le r$ and eventually $K(X) \le X^{1/20}$ with
  $1 \le \text{rank}(X, i) \le K(X)$, the $r$-th excess moment tends to $0$
  (strengthening the manuscript’s $r < 299/40$ and $r < 71/10$ bounds).
- **Discrete step-ladder `(1.6)`:** For $c > 0$ and $\varepsilon > 0$ at
  $k(p) = \lfloor c\sqrt{p}/\log p \rfloor$, mean work lies within
  $C X^{-4167/14012 + \varepsilon}$ of $1 + \lfloor c^2/16 \rfloor$ when
  $\lfloor c^2/16 \rfloor < c^2/16$, and inside
  $[m - C X^{-4167/14012 + \varepsilon}, m + 1 + C X^{-4167/14012 + \varepsilon}]$
  when $c^2/16 = m \in \mathbb{N}$ ($m \ge 1$). For fixed $0 < \kappa < 4$ and
  $\varepsilon > 0$, any rank rule satisfying
  $1 \le k(i) \le \lfloor (4 - \kappa)\sqrt{p_i}/\log p_i \rfloor$ has mean work
  in $[1, 1 + C X^{-4167/14012 + \varepsilon}]$.
- **Logarithmic and power-rank continuum `(1.7)`–`(1.8)`:** For $c > 0$ and
  $\gamma < 1$, mean work at $\lfloor c\sqrt{p}(\log p)^{-\gamma} \rfloor$ lies
  within $C((\log X)^{1 - 2\gamma} + 1)$ of $(c^2/16)(\log X)^{2 - 2\gamma}$.
  For $c > 0$ and $1/2 \le \beta < 1$, the normalized power-rank mean lies within
  $C/\log X$ of $c^2(2^{2\beta} - 1)/(32\beta)$. For $c > 0$ and strict
  $1/2 < \beta < 1$, pointwise normalized step counts tend to $c^2/16$
  (strengthening the manuscript’s $17/30 < \beta < 1$).

### Theorem 2 — Bit-cell phase transition, mod-64 quantization, and post-Theorem-2 Corollary

`FermatRank.theorem_2_bit_cell_phase_transition` covers ten clauses:

- **Exact characterization `(1.1)`–`(1.2)`, `(1.11)`, `(5.1)`:** For $\ell \ge 4$
  and odd primes $2 < p < q$ with $2^{\ell - 1} \le pq < 2^\ell$, the step count
  equals $1 + \lfloor (\sqrt{q} - \sqrt{p})^2 / 4 \rfloor$, satisfies
  $T(p, q) \le t \iff q < (\sqrt{p} + 2\sqrt{t})^2$ for $t \ge 1$, hits the
  $W_\ell$-prefix window if and only if $q \le Q_\ell(p)$, and for $p = p_i$,
  $q = p_{i+k}$ ($k \ge 1$) satisfies
  $q \le Q_\ell(p) \iff k \le \pi(Q_\ell(p)) - \pi(p)$.
- **Unordered dyadic prime pairs `(1.12)`:** As $X \to \infty$, the prefix-hit
  fraction divided by $\log X / \sqrt{X}$ tends to
  $(4 c_*/3)(2^{3/2} - 1)$.
- **Mod-64 quantization `(1.13)`:** For all $\ell \ge 1$ and $0 \le \alpha \le 1$,
  $|t_\ell(\alpha) - (\alpha - (\alpha^2 + 32 + ((-\ell^2)\bmod 64)/2)/\ell)| \le 2113/\ell^2$.
- **Bit-cell miss probability and decay `(1.14)`:** For every $A \in \mathbb{R}$,
  uniformly over $0 \le \alpha \le 1$ as $\ell \to \infty$, the cohort is nonempty
  and the miss probability lies within $C_A/\ell^A$ of the $\operatorname{li}$-ratio
  and within $C_1/\ell$ of $\Phi_{\mathrm{cell}}(\alpha) = (1 - 2^{-\alpha/2})/(1 - 2^{-1/2})$.
  For every $\varepsilon > 0$ as $\ell \to \infty$, the critical ($\alpha = 0$)
  miss fraction and, for any $c > 0$, the fixed-coefficient opposite-phase
  fraction (misses for $c \le c_*$, including $c = c_*$, and hits for $c > c_*$)
  are each at most $A \cdot 2^{-(4167/28024 - \varepsilon)\ell}$.
- **Post-Theorem-2 Corollary (moving and exact critical offsets):** As
  $\ell \to \infty$, at $\alpha_\ell = 32 d_\ell/\ell$ the miss fraction satisfies
  the asymptotic $(256\log 2 / (1 - 2^{-1/2}))(d_\ell^2/\ell^3) + O(\ell^{-4})$,
  and at $\alpha_* = \ell(\sqrt{1 + 64 d_\ell/\ell^2} - 1)$ it is at most
  $C/\ell^A$ for every $A \in \mathbb{R}$.
- **Post-window mean excess `(1.15)`:** As $\ell \to \infty$, uniformly over
  $0 \le \alpha \le 1$, the cohort mean of `postWindowExcess` lies within an
  additive constant $C$ of
  $(\ell/64)(\alpha - 2(1 - 2^{-\alpha/2})/\log 2)/(1 - 2^{-1/2})$ (an asymptotic
  for fixed $0 < \alpha \le 1$ and $O(1)$ at $\alpha = 0$), while at $\alpha = 0$
  it is at most $A \cdot 2^{-(4167/28024 - \varepsilon)\ell}$ for every
  $\varepsilon > 0$.

### Theorem 3 — Simultaneous midpoint prediction and worst-case restart cost

`FermatRank.theorem_3_simultaneous_prediction_and_restart` fixes
$0 < \nu < 1/3$ and coefficient cap $S = \exp((\log X)^\nu)$:

- **Moving-window bad sets `(1.16)`:** For every $\varepsilon > 0$ and
  sufficiently large $X$, uniformly over $0 \le H \le X$, the moving-window bad
  set $W \subseteq [X, 2X]$ satisfies
  $\operatorname{vol}(W) + |W \cap \mathbb{Z}| \le C X^{9845/14012 - 1/2 + \varepsilon}(H + \sqrt{X})$.
  At $H = X^\gamma$ with $0 \le \gamma < 3/2 - 9845/14012 = 11173/14012$, the
  bad fractions of real origins in $[X, 2X]$, integer origins in
  $[\lceil X \rceil, \lfloor 2X \rfloor]$, and prime origins in $(X, 2X]$ all
  tend to $0$.
- **Worst-case restart moments, adaptive mean, and Markov tail `(1.17)`:** For
  every $\varepsilon > 0$ and sufficiently large $X$, uniformly over
  $1 \le r \le r_0$, the $r$-th moment of the worst-case restart cost is at most
  $C X^{-4167/14012 + \varepsilon}$. Every admissible coefficient assignment
  ($0 < c \le S$, $\lfloor c\sqrt{p_i} \rfloor \ge 1$) on $P = \text{primeStartIndices } X$
  has mean total tests $1 + B(i, c)$ in $[1, 1 + C X^{-4167/14012 + \varepsilon}]$,
  and for every $u \ge 1$, the fraction of $i \in P$ admitting an admissible $c$
  with $B(i, c) \ge u$ is at most $C X^{-4167/14012 + \varepsilon} u^{-r_0}$.

## Proof inputs, divergences, and verification

The manuscript proves Theorems 1–3 unconditionally via Guth–Maynard
(Corollaries 1.3–1.4), Gafni–Tao (Theorem 1.3, Tables 1–2), Tao–Trudgian–Yang
(Theorem 12.8), and Järviniemi (Theorems 1.1–1.2). In `Solution.lean`, those
short-interval prime-gap and zero-density inputs are discharged using
`riemannHypothesis` in the `Main` module of the pinned Lean `v4.35.0`
module-system port `shaikidris/grh-compact-module` of `lsernau/grh-lean`
(Apache-2.0, originally authored by Levent Alpöge with Claude), while retaining
Theorem 1’s explicit `RiemannHypothesis →` mean-work clause verbatim. The
formalization strengthens the manuscript in Theorem 1 Clauses 1.5 (all
$1 \le r$) and 1.11 (all $1/2 < \beta < 1$), makes constants uniform in
$r \in [1, r_0]$ in Clauses 1.1 and 3.3 and in $\alpha \in [0, 1]$ in Clause
2.9, gives an explicit $2113/\ell^2$ bound in Clause 2.3, and merges $c = c_*$
into the $c \le c_*$ miss branch in Clause 2.6. Propositions 1–2, both
post-Theorem-3 Corollaries (including equation `(1.18)`), the Section 5.2
one-center exceptional-set theorem, the quadratic-residue center filter, Section
5.3 certificate, Section 5.5 equations `(5.6)`–`(5.7)`, and Appendices A–B are
outside the selected Comparator surface.

The project uses Lean `v4.35.0` (`844` local `.lean` files plus `794` modules
from the pinned `grh-compact-module` dependency). `Challenge.lean` imports
`Mathlib` only and contains three deliberate theorem holes; `Solution.lean`
imports `PrimeNumberTheoremAnd` and `grh-compact-module` (the manifest also
carries the non-inherited toolchain/supporting package pins `PrimeCert`,
`leancert`, `checkdecls`, and `LeanArchitect`) and depends strictly on Lean’s
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Dependency
pins and earlier verification records are maintained separately.
[Source provenance](SOURCE_PROVENANCE.md) · [Local verification](LOCAL_VERIFICATION.md)
