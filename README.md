# Quantum Tensor Entropy (`QTE`): Regularized Crofton Entanglement, Geometric Superadditivity, and Finite Holographic Bounds

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000047.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000047)

**Author:** Edwin Jongsma  
**Stack:** 100% standalone Lean 4 (`v4.35.0-rc2`) + Mathlib (`0 sorry` in `Solution.lean`, zero external Lean imports, standard axioms `[propext, Quot.sound, Classical.choice]` only).

## Overview

This repository provides a self-contained Lean 4 + Mathlib formalization of **25 theorems** in multipartite quantum information theory studying **Crofton-weighted von Neumann cut entanglement functionals** over finite Euclidean geometries, built directly on Mathlib's Hermitian matrix spectrum (`Matrix.IsHermitian.eigenvalues`).

On the 4-corner unit square (the smallest non-laminar geometry with crossing 2-body cuts `{0, 1}` and `{1, 2}`), the single-copy Crofton supremum over invertible local filters (SLOCC) is

$$\Phi_\square(T) := \sup_{A = \bigotimes_{s \in \mathrm{Fin}\,4} \mathrm{GL}_{d_s}(\mathbb{C})} \left[ w_1 \sum_{s=0}^{3} S(\{s\}; A \cdot T) + w_2 \big(S(\{0,1\}; A \cdot T) + S(\{1,2\}; A \cdot T)\big) \right],$$

with exact planar Crofton weights $w_1 = 1 - \frac{\sqrt{2}}{2}$ and $w_2 = \sqrt{2} - 1$ (total mean width $2$), and its multi-copy regularization is

$$\Phi_\square^\infty(T) := \sup_{k \ge 1} \frac{1}{k}\,\Phi_\square(T^{\otimes k}) = \lim_{k \to \infty} \frac{1}{k}\,\Phi_\square(T^{\otimes k}), \qquad \zeta_\square^\infty(T) := 2^{\Phi_\square^\infty(T)/2}.$$

## Formalized Theorems (`namespace QTE`)

All 25 public theorems in [Challenge.lean](Challenge.lean) are proved in [Solution.lean](Solution.lean) and listed in [comparator.json](comparator.json).

### Group I — Crossing-Cut Single-Copy Superadditivity, Phase Sensitivity, Catalysis, and QIT Benchmarks

| Manuscript Ref | Lean 4 Identifier (`QTE.*`) | Summary & Hypotheses |
|---|---|---|
| **Theorem 1.1** | `QTE.bmix_single_copy_upper` | Single-copy upper bound $\Phi_\square(B_{\mathrm{mix}}) \le 221/100$ on the crossing-Bell superposition $B_{\mathrm{mix}} = |\Phi^+\rangle_{01}|\Phi^+\rangle_{23} + |\Phi^+\rangle_{12}|\Phi^+\rangle_{30}$. |
| **Theorem 1.2** | `QTE.bmix_two_copy_lower` | Two-copy lower bound $\Phi_\square(B_{\mathrm{mix}} \otimes B_{\mathrm{mix}}) > 444/100$. |
| **Theorem 1.3** | `QTE.bmix_refutes_single_copy_additivity` | Refutes universal single-copy tensor-product additivity $\Phi_\square(T \otimes U) = \Phi_\square(T) + \Phi_\square(U)$ for nonzero 4-partite tensors (witnessed by $B_{\mathrm{mix}} \otimes B_{\mathrm{mix}}$). |
| **Theorem 1.4** | `QTE.bmixI_phase_sensitivity` | Strict phase sensitivity $\Phi_\square(B_{\mathrm{mix}}) < \Phi_\square(B_{\mathrm{mix}}^{(i)})$ under relative phase $i$ between horizontal and vertical Bell pairings. |
| **Theorem 1.5** | `QTE.w4_bmix_catalysis` | Zero-gap cross-tensor catalysis $\Phi_\square(W_4) + \Phi_\square(B_{\mathrm{mix}}) < \Phi_\square(W_4 \otimes B_{\mathrm{mix}})$ despite $W_4$ having zero self-regularization gap. |
| **Theorem 1.6** | `QTE.w4_reg_exact` | Exact regularized Crofton entanglement of the non-rank-tight 4-qubit $W$ state: $\Phi_\square^\infty(W_4) = 4 w_1 (2 - \frac{3}{4}\log_2 3) + 2 w_2$. |
| **Theorem 1.7** | `QTE.w4_reg_strict_hierarchy` | Strict hierarchy $0 < \Phi_\square^\infty(W_4) < \Phi_\square^\infty(\mathrm{GHZ}_4) < \Phi_\square^\infty(B_{\mathrm{mix}})$ and $\Phi_\square^\infty(\mathrm{GHZ}_4) < \Phi_\square^\infty(\mathrm{Cluster}_4) < \Phi_\square^\infty(\mathrm{AME}(4,3))$. |
| **Theorem 1.8** | `QTE.qit_benchmark_table` | Certified single-copy and regularized benchmark table for $\mathrm{GHZ}_4$, $\mathrm{Cluster}_4$, $\mathrm{AME}(4,3)$, $W_4$, and $B_{\mathrm{mix}}$. |

### Group II — Regularized Unit-Square Functional Axioms & Cut-Rank-Tight Additivity

| Manuscript Ref | Lean 4 Identifier (`QTE.*`) | Summary & Hypotheses |
|---|---|---|
| **Theorem 2.1** | `QTE.reg_exists` | For any nonzero 4-partite tensor $T$, $\Phi_\square(T^{\otimes k})/k \to \Phi_\square^\infty(T)$ as $k \to \infty$ (Fekete's lemma). |
| **Theorem 2.2** | `QTE.reg_diagonal` | For every $q \ge 1$, $\Phi_\square^\infty(\mathrm{diagonal}\;4\;q) = 2\log_2 q$. |
| **Theorem 2.3** | `QTE.reg_mono` | SLOCC monotonicity: $\Phi_\square^\infty(A \cdot T) \le \Phi_\square^\infty(T)$ whenever $A \cdot T \ne 0$. |
| **Theorem 2.4** | `QTE.reg_pow` | Power homogeneity: $\Phi_\square^\infty(T^{\otimes m}) = m\,\Phi_\square^\infty(T)$ for $T \ne 0$ and $m \ge 1$. |
| **Theorem 2.5** | `QTE.reg_superadd` | Superadditivity: $\Phi_\square^\infty(T) + \Phi_\square^\infty(U) \le \Phi_\square^\infty(T \otimes U)$ for all nonzero $T, U$. |
| **Theorem 2.6** | `QTE.reg_add_of_rank_tight` | Exact additivity $\Phi_\square^\infty(T \otimes U) = \Phi_\square^\infty(T) + \Phi_\square^\infty(U)$ whenever nonzero $T, U$ both saturate `squareCutRankBound`. |
| **Theorem 2.7** | `QTE.reg_add_diagonal_right` | Exact additivity with a diagonal right factor $\mathrm{diagonal}\;4\;q$ ($q \ge 1$) whenever nonzero $T$ saturates `squareCutRankBound`. |
| **Theorem 2.8** | `QTE.reg_directSum_lse` | Direct-sum log-sum-exp lower bound $\zeta_\square^\infty(T_1) + \zeta_\square^\infty(T_2) \le \zeta_\square^\infty(T_1 \oplus T_2)$ for all nonzero $T_1, T_2$. |

### Group III — Beyond-Rank-Tight Additivity and Crossing-Cut Direct Sums

| Manuscript Ref | Lean 4 Identifier (`QTE.*`) | Summary & Hypotheses |
|---|---|---|
| **Theorem 3.1** | `QTE.w4_tensorProd_le` | For any nonzero $U$ admitting cut-rank factorizations `HasCutRank U {0,1} r01` ($r_{01} \ge 1$) and `HasCutRank U {1,2} r12` ($r_{12} \ge 1$), upper-bounds $\Phi_\square^\infty(W_4 \otimes U)$ by $\Phi_\square^\infty(W_4) + w_1 \sum_s \log_2 d_U(s) + w_2 (\log_2 r_{01} + \log_2 r_{12})$. |
| **Theorem 3.2** | `QTE.w4_tensorProd_add_of_rank_tight` | Exact additivity $\Phi_\square^\infty(W_4 \otimes U) = \Phi_\square^\infty(W_4) + \Phi_\square^\infty(U)$ for any nonzero 1-body full-dimension-tight, 2-body cut-rank-tight $U$ (saturating the ambient 1-body-dimension and 2-body-cut-rank bound $r_{01}, r_{12} \ge 1$; strictly beyond the rank-tight locus since $W_4$ is non-rank-tight). |
| **Theorem 3.3** | `QTE.regZeta_D02_directSum_D13` | Exact direct-sum additivity $\zeta_\square^\infty(D_{02} \oplus D_{13}) = \zeta_\square^\infty(D_{02}) + \zeta_\square^\infty(D_{13})$ on crossing diagonal Bell pairs. |
| **Theorem 3.4** | `QTE.regZeta_D02q_directSum_D13q` | Exact direct-sum additivity $\zeta_\square^\infty(D_{02}^{(q)} \oplus D_{13}^{(q)}) = \zeta_\square^\infty(D_{02}^{(q)}) + \zeta_\square^\infty(D_{13}^{(q)})$ for all $q \ge 1$, with exact closed forms $\Phi_\square^\infty(D_{02}^{(q)}) = \Phi_\square^\infty(D_{13}^{(q)}) = \sqrt{2}\log_2 q$ and $\Phi_\square^\infty(D_{02}^{(q)} \oplus D_{13}^{(q)}) = 2 + \sqrt{2}\log_2 q$. |
| **Theorem 3.5** | `QTE.regCrofton_E01_directSum_E12_le` | Non-trivial sub-naive regularized upper bound $\Phi_\square^\infty(E_{01} \oplus E_{12}) \le 9(1 - \sqrt{2}/2) + 2(3\sqrt{2}/2 - 2)\log_2 3 \approx 3.020615$ ($0.020615$ bits above the numerical target $3.000000$). |
| **Theorem 3.6** | `QTE.regCrofton_E01_directSum_E12_lt_naive` | Strict separation of $\Phi_\square^\infty(E_{01} \oplus E_{12})$ below the naive cut-rank bound $(1 - \sqrt{2}/2)(3 + 2\log_2 3) + 2(\sqrt{2} - 1)\log_2 3$. |

### Group IV — Finite Holographic RT Bounds, General $\mathbb{R}^d$ Geometries, and Laminar Zero-Gap

| Manuscript Ref | Lean 4 Identifier (`QTE.*`) | Summary & Hypotheses |
|---|---|---|
| **Theorem 4.1** | `QTE.crofton_le_rt_mincut` | For any finite 4-boundary tensor network `N` with injective boundary map and nonzero contraction `tnContract N`, bounds both $\Phi_\square$ and $\Phi_\square^\infty$ by the Crofton-weighted Ryu–Takayanagi min-cut area `rtCroftonBound N hinj` (with `rtMinCutArea` minimizing `rtCutArea` over homologous bulk cuts); certifies exact saturation on `ame43Net` ($2\sqrt{2}\log_2 3$) and strict bulk bottleneck separation on `hbridgeNet`. |
| **Theorem 4.2** | `QTE.general_Rd_reg_additive` | For any finite placement `x : Fin N → (Fin d → ℝ)`, finite direction set `dirs`, and nonnegative weights `μ` on `dirs`, and for all nonzero tensors $T, U$: proves regularized limit existence, `cutRankBoundRd` upper bound, power homogeneity, superadditivity, exact additivity on cut-rank-tight (Part 3) and full-dimension-tight (Part 4) tensors, exact diagonal evaluation for $q \ge 1$, and unit-square segment-normalized total mean width $2$. *(Part (4) uses $\prod_{s \in L} d(s)$ rather than $\min$, so it is non-trivial on balanced-cut geometries and collapses to $d = (1,\dots,1)$ on convex $N \ge 3$ placements with positive singleton weights.)* |
| **Theorem 4.3** | `QTE.laminar_zero_gap` | Explicit SVD-whitening benchmark proving zero regularization gap (`weightedCutSup = regWeightedCutSup = weightedCutRankBound`) and exact single-copy additivity: (1) for arbitrary nonzero 4-partite tensors on any single-cut weight `singleCutWeight k c` ($c \ge 0$), and (2) for nonzero bipartite product tensors `bipartiteProd M01 M23` on any nonnegative weight function $w$ supported on the 5-cut laminar tree `laminarTreeCuts` (note: $M_{01} \otimes M_{23}$ also saturates the crossing-cut unit-square bound at single copy). |

## Honest Scope, Baseline Partition & Open Conjectures

- **Classical / adapted baselines vs. program contributions:**
  - *Classical / adapted baselines:* Group II (`Theorems 2.1–2.8`, Fekete/Strassen/CVZ structural framework), classical benchmark entries in `Theorem 1.8` ($\mathrm{GHZ}_4$, $\mathrm{Cluster}_4$, $\mathrm{AME}(4,3)$), `Theorem 4.1` (Crofton-weighted formalization of the finite tensor-network min-cut and AME saturation bound of Pastawski et al. 2015, Hayden et al. 2016, and Czech et al. 2015), standard diagonal and unit-square mean-width evaluations in `Theorem 4.2(5)–(6)`, and `Theorem 4.3` (elementary single-cut SVD whitening and decoupled bipartite-product laminar baseline; general 1-body laminar zero-gap is due to Christandl–Vrana–Zuiddam 2023).
  - *Program-specific crossing-cut contributions:* `Theorems 1.1–1.7` and `3.1–3.6`, together with the general-$\mathbb{R}^d$ discretized Crofton lifting in `Theorem 4.2(1)–(4)`.
- **General $\mathbb{R}^d$ additivity (`Theorem 4.2`):** Proved for nonzero cut-rank-tight (Part 3) and full-dimension-tight (Part 4) tensors over arbitrary finite placements `x : Fin N → (Fin d → ℝ)` and finite nonnegative direction measures `(dirs, μ)`; because Part (4) uses $\prod_{s \in L} d(s)$ rather than $\min(\prod_{s \in L} d(s), \prod_{s \notin L} d(s))$, it is non-trivial only on balanced-cut geometries (e.g., $N=2$ Bell pairs) and collapses to $d = (1,\dots,1)$ on convex $N \ge 3$ placements with positive singleton weights.
- **Laminar zero-gap benchmark (`Theorem 4.3`):** Proved for arbitrary nonzero 4-partite tensors on any single cut ($c \ge 0$), and for nonzero bipartite products `bipartiteProd M01 M23` on any nonnegative weight function $w$ supported on the 5-cut laminar tree `laminarTreeCuts` (noting that `bipartiteProd M01 M23` also saturates the crossing-cut unit square at single copy, so Part (2) does not separate laminar from crossing cut families).
- **Open conjectures (not claimed):** Universal regularized tensor-product additivity $\Phi_\square^\infty(T \otimes U) = \Phi_\square^\infty(T) + \Phi_\square^\infty(U)$ for arbitrary non-rank-tight crossing-cut tensors $T, U$, and universal direct-sum additivity of $\zeta_\square^\infty$, remain open conjectures.
- **Companion manuscript numerical benchmarks (`paper/main.tex`, Section 5):** Alongside the 25 Lean 4 theorems, Section 5 of the companion manuscript includes a 10-digit unrestricted complex $\mathrm{GL}^4$ crossing-cut sweep (Section 5.1) and noiseless pure graph-state Crofton / homologous RT min-cut benchmarks scaling from 4-qubit unit cells up to 16q–135q processor layouts and 105-qubit beyond-planar coupling designs (Section 5.2, clearly separated from the Lean-checked theorems).
- **Priority disclaimer:** Wider literature priority outside the cited references is unknown.

## Verification

Pinned toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (`065356127b1dc0016f66b7283ce0ce2c4055aa55`).

- `Challenge.lean` compiles cleanly (only the 25 deliberate `sorry` placeholders in the theorem bodies; `sorry_in_definitions: 0`).
- `Solution.lean` (publicly importing `Solution/Defs.lean` and privately importing `Solution/Part1.lean`–`Part4.lean`) compiles with `-DwarningAsError=true` (`0` errors, `0` warnings, `0` `sorry`, with six stylistic warning linters — `unusedVariables`, `deprecated`, `unusedSimpArgs`, `unusedTactic`, `unnecessarySeqFocus`, `unreachableTactic` — disabled in `Solution/Part1..4.lean`).
- All 25 compared theorems depend only on Lean's three standard axioms (`[propext, Quot.sound, Classical.choice]`).

## References & Provenance

- V. Strassen, *Relative bilinear complexity and matrix multiplication*, J. Reine Angew. Math. 375/376 (1987), 406–443; *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152; *Degeneration and complexity of bilinear maps*, J. Reine Angew. Math. 413 (1991), 127–180.
- M. Christandl, P. Vrana, and J. Zuiddam, *Universal points in the asymptotic spectrum of tensors*, J. Amer. Math. Soc. 36 (2023), 31–79 (`arXiv:1709.07851`).
- S. Ryu and T. Takayanagi, *Holographic Derivation of Entanglement Entropy from the anti–de Sitter Space/Conformal Field Theory Correspondence*, Phys. Rev. Lett. 96 (2006), 181602.
- B. Czech, L. Lamprou, S. McCandlish, and J. Sully, *Integral geometry and holography*, JHEP 10 (2015), 175 (`arXiv:1505.05515`).
- F. Pastawski, B. Yoshida, D. Harlow, and J. Preskill, *Holographic quantum error-correcting codes: Toy models for the bulk/boundary correspondence*, JHEP 06 (2015), 149 (`arXiv:1503.06237`).
- P. Hayden, S. Nezami, X.-L. Qi, N. Thomas, M. Walter, and Z. Yang, *Holographic duality from random tensor networks*, JHEP 11 (2016), 009 (`arXiv:1601.01694`).
- OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, preprint, November 24, 2026 (`https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026`). *Provenance note:* This preprint (and its independent Apache-2.0 Lean 4 formalization) introducing Euclidean tensor prices and convex-hull mean-width functionals motivated the present program's unit-square and general-$\mathbb{R}^d$ Crofton entanglement functionals. All definitions and proofs in this repository are 100% standalone Lean 4 + Mathlib with zero copied code or external Lean imports beyond Mathlib.

## License

MIT License — Copyright (c) 2026 Edwin Jongsma. See [LICENSE](LICENSE).
