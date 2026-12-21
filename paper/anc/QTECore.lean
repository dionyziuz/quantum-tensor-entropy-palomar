module

public import Solution.Defs

import Solution.Part4

@[expose] public section

/-!
# Self-Contained Solution: Quantum Tensor Entropy (QTE)

Author: Edwin Jongsma

Proves all 25 public theorems under `namespace QTE` with zero `sorry`, zero `admit`,
zero `native_decide`, zero warnings under `-DwarningAsError=true` (with six stylistic warning
linters — `unusedVariables`, `deprecated`, `unusedSimpArgs`, `unusedTactic`,
`unnecessarySeqFocus`, `unreachableTactic` — disabled in `Solution/Part1..4.lean`), and only
Lean's three standard axioms (`[propext, Quot.sound, Classical.choice]`). All internal proof
helpers live in privately imported `Solution.Part1..4` submodules (while `Solution.Defs` is
publicly imported), and every public definition and theorem statement matches `Challenge.lean`
character-for-character.
-/

namespace QTE

/-- **Theorem 1.1 (Single-Copy Upper Bound for `Bmix`):**
The single-copy unit-square Crofton supremum of the crossing-Bell superposition
`Bmix = |Phi+>_01 |Phi+>_23 + |Phi+>_12 |Phi+>_30` satisfies `squareCroftonSup Bmix ≤ 221 / 100`. -/
theorem bmix_single_copy_upper :
    squareCroftonSup Bmix ≤ (221 : ℝ) / 100 := by
  exact qte_bmix_single_copy_upper

/-- **Theorem 1.2 (Two-Copy Lower Bound for `Bmix ⊗ Bmix`):**
The two-copy unit-square Crofton supremum satisfies `444 / 100 < squareCroftonSup (tensorProd Bmix Bmix)`. -/
theorem bmix_two_copy_lower :
    (444 : ℝ) / 100 < squareCroftonSup (tensorProd Bmix Bmix) := by
  exact qte_bmix_two_copy_lower

/-- **Theorem 1.3 (Refutation of Single-Copy Crossing-Cut Additivity):**
The single-copy unit-square Crofton supremum `squareCroftonSup` is not additive under tensor
products of nonzero 4-partite tensors (witnessed by `Bmix ⊗ Bmix`, with a strict gap `> 0.02` bits). -/
theorem bmix_refutes_single_copy_additivity :
    ¬ (∀ (d₁ d₂ : Fin 4 → ℕ) (T : Tensor 4 d₁) (U : Tensor 4 d₂),
        T ≠ 0 → U ≠ 0 →
        squareCroftonSup (tensorProd T U) =
          squareCroftonSup T + squareCroftonSup U) := by
  exact qte_bmix_refutes_target_3

/-- **Theorem 1.4 (Phase Sensitivity of `Bmix` vs. `BmixI`):**
Introducing a relative `i` phase between the horizontal and vertical Bell pairings strictly
increases the single-copy unit-square Crofton supremum: `squareCroftonSup Bmix < squareCroftonSup BmixI`. -/
theorem bmixI_phase_sensitivity :
    squareCroftonSup Bmix < squareCroftonSup BmixI := by
  exact c49_bmixI_phase_sensitivity

/-- **Theorem 1.5 (Zero-Gap Cross-Tensor Catalysis `W4 ⊗ Bmix`):**
Although `W4` has zero self-regularization gap (`Theorem 1.6`), it strictly catalyzes `Bmix` at
single copy: `squareCroftonSup W4 + squareCroftonSup Bmix < squareCroftonSup (tensorProd W4 Bmix)`. -/
theorem w4_bmix_catalysis :
    squareCroftonSup W4 + squareCroftonSup Bmix <
      squareCroftonSup (tensorProd W4 Bmix) := by
  exact c53_w4_bmix_catalysis

/-- **Theorem 1.6 (Exact Regularized Value of `W4`):**
The regularized unit-square Crofton entanglement of the non-rank-tight 4-qubit W state `W4` equals
its single-copy value `4 * w1 * (2 - (3 / 4) * log_2 3) + 2 * w2`. -/
theorem w4_reg_exact :
    regSquareCroftonSup W4 =
      4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact c37_w4_reg_exact

/-- **Theorem 1.7 (Strict Regularized Entanglement Hierarchy):**
Certifies the strict ordering `0 < Φ_□^∞(W4) < Φ_□^∞(GHZ_4) < Φ_□^∞(Bmix)`,
`Φ_□^∞(GHZ_4) < Φ_□^∞(Cluster4) < Φ_□^∞(AME43)`. -/
theorem w4_reg_strict_hierarchy :
    0 < regSquareCroftonSup W4 ∧
    regSquareCroftonSup W4 < regSquareCroftonSup (diagonal 4 2) ∧
    regSquareCroftonSup (diagonal 4 2) < regSquareCroftonSup Bmix ∧
    regSquareCroftonSup (diagonal 4 2) < regSquareCroftonSup Cluster4 ∧
    regSquareCroftonSup Cluster4 < regSquareCroftonSup AME43 := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact c37_w4_reg_strict_hierarchy

/-- **Theorem 1.8 (Certified QIT Benchmark Table):**
Simultaneously certifies single-copy and regularized unit-square Crofton values (and bounds)
for `GHZ_4 = diagonal 4 2`, `Cluster4`, `AME43`, `W4`, and `Bmix`. -/
theorem qit_benchmark_table :
    (squareCroftonSup (diagonal 4 2) = 2 ∧
      regSquareCroftonSup (diagonal 4 2) = 2) ∧
    (squareCroftonSup Cluster4 = 2 * Real.sqrt 2 ∧
      regSquareCroftonSup Cluster4 = 2 * Real.sqrt 2) ∧
    (squareCroftonSup AME43 = 2 * Real.sqrt 2 * (Real.log 3 / Real.log 2) ∧
      regSquareCroftonSup AME43 = 2 * Real.sqrt 2 * (Real.log 3 / Real.log 2)) ∧
    (squareCroftonSup W4 =
        4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 ∧
      4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 ≤
        regSquareCroftonSup W4 ∧
      regSquareCroftonSup W4 ≤ 2) ∧
    (squareCroftonSup Bmix ≤ (221 : ℝ) / 100 ∧
      (222 : ℝ) / 100 < regSquareCroftonSup Bmix) := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact qte_qit_benchmark_table

/-- **Theorem 2.1 (Existence of Regularized Limit via Fekete's Lemma):**
For every nonzero 4-partite tensor `T`, `squareCroftonSup (tensorPow4 T k) / k` converges as
`k → ∞` to `regSquareCroftonSup T`. -/
theorem reg_exists {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) :
    Filter.Tendsto (fun k : ℕ => squareCroftonSup (tensorPow4 T k) / (k : ℝ))
      Filter.atTop (nhds (regSquareCroftonSup T)) := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact qte_reg_exists hT

/-- **Theorem 2.2 (Regularized Value on Diagonal `GHZ_q` Tensors):**
For every `q ≥ 1`, `regSquareCroftonSup (diagonal 4 q) = 2 * log_2 q`. -/
theorem reg_diagonal (q : ℕ) (hq : 1 ≤ q) :
    regSquareCroftonSup (diagonal 4 q) = 2 * Real.log (q : ℝ) / Real.log 2 := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact qte_reg_diagonal q hq

/-- **Theorem 2.3 (SLOCC Monotonicity of Regularized Crofton Entanglement):**
For any 4-partite tensor `T` and local linear operators `A` with `localFilterAct A T ≠ 0`,
`regSquareCroftonSup (localFilterAct A T) ≤ regSquareCroftonSup T`. -/
theorem reg_mono {dim : Fin 4 → ℕ} (T : Tensor 4 dim)
    (A : ∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hAT : localFilterAct A T ≠ 0) :
    regSquareCroftonSup (localFilterAct A T) ≤ regSquareCroftonSup T := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact qte_reg_mono T A hAT

/-- **Theorem 2.4 (Power Homogeneity):**
For every nonzero 4-partite tensor `T` and every `m ≥ 1`,
`regSquareCroftonSup (tensorPow4 T m) = m * regSquareCroftonSup T`. -/
theorem reg_pow {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    regSquareCroftonSup (tensorPow4 T m) = (m : ℝ) * regSquareCroftonSup T := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact qte_reg_pow hT m hm

/-- **Theorem 2.5 (Regularized Superadditivity):**
For all nonzero 4-partite tensors `T` and `U`,
`regSquareCroftonSup T + regSquareCroftonSup U ≤ regSquareCroftonSup (tensorProd T U)`. -/
theorem reg_superadd {d₁ d₂ : Fin 4 → ℕ} {T : Tensor 4 d₁} {U : Tensor 4 d₂}
    (hT : T ≠ 0) (hU : U ≠ 0) :
    regSquareCroftonSup T + regSquareCroftonSup U ≤
      regSquareCroftonSup (tensorProd T U) := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact qte_reg_superadd hT hU

/-- **Theorem 2.6 (Regularized Additivity for Cut-Rank-Tight Tensors):**
If nonzero 4-partite tensors `T` and `U` both saturate their unit-square cut-rank upper bounds
(`squareCutRankBound T ≤ regSquareCroftonSup T` and similarly for `U`), then
`regSquareCroftonSup (tensorProd T U) = regSquareCroftonSup T + regSquareCroftonSup U`. -/
theorem reg_add_of_rank_tight {d₁ d₂ : Fin 4 → ℕ}
    (T : Tensor 4 d₁) (U : Tensor 4 d₂) (hT : T ≠ 0) (hU : U ≠ 0)
    (hT_tight : squareCutRankBound T ≤ regSquareCroftonSup T)
    (hU_tight : squareCutRankBound U ≤ regSquareCroftonSup U) :
    regSquareCroftonSup (tensorProd T U) =
      regSquareCroftonSup T + regSquareCroftonSup U := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact c24_qte_reg_add_of_rank_tight T U hT hU hT_tight hU_tight

/-- **Theorem 2.7 (Regularized Additivity with a Diagonal Factor):**
If a nonzero 4-partite tensor `T` is cut-rank-tight (`squareCutRankBound T ≤ regSquareCroftonSup T`)
and `q ≥ 1`, then `regSquareCroftonSup (tensorProd T (diagonal 4 q)) = regSquareCroftonSup T + regSquareCroftonSup (diagonal 4 q)`. -/
theorem reg_add_diagonal_right {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (hT : T ≠ 0)
    (hT_tight : squareCutRankBound T ≤ regSquareCroftonSup T)
    (q : ℕ) (hq : 1 ≤ q) :
    regSquareCroftonSup (tensorProd T (diagonal 4 q)) =
      regSquareCroftonSup T + regSquareCroftonSup (diagonal 4 q) := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact c25_qte_reg_add_diagonal_right T hT hT_tight q hq

/-- **Theorem 2.8 (Direct-Sum Log-Sum-Exp Lower Bound):**
For all nonzero 4-partite tensors `T₁, T₂`,
`2 ^ (regSquareCroftonSup T₁ / 2) + 2 ^ (regSquareCroftonSup T₂ / 2) ≤ 2 ^ (regSquareCroftonSup (directSum T₁ T₂) / 2)`. -/
theorem reg_directSum_lse {dim₁ dim₂ : Fin 4 → ℕ}
    (T₁ : Tensor 4 dim₁) (T₂ : Tensor 4 dim₂) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) :
    (2 : ℝ) ^ (regSquareCroftonSup T₁ / 2) +
      (2 : ℝ) ^ (regSquareCroftonSup T₂ / 2) ≤
      (2 : ℝ) ^ (regSquareCroftonSup (directSum T₁ T₂) / 2) := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact c41_qte_reg_directSum_lse T₁ T₂ hT₁ hT₂

/-- **Theorem 3.1 (Non-Rank-Tight Upper Bound for `W4 ⊗ U`):**
For any nonzero 4-partite tensor `U` with `{0,1}`-cut rank `≤ r01` (`1 ≤ r01`) and `{1,2}`-cut
rank `≤ r12` (`1 ≤ r12`), `regSquareCroftonSup (tensorProd W4 U)` is bounded above by
`regSquareCroftonSup W4 + (1 - √2 / 2) * ∑_s log_2(dU s) + (√2 - 1) * (log_2 r01 + log_2 r12)`. -/
theorem w4_tensorProd_le {dU : Fin 4 → ℕ}
    (U : Tensor 4 dU) (hU : U ≠ 0) {r01 r12 : ℕ} (hr01 : 1 ≤ r01) (hr12 : 1 ≤ r12)
    (h01 : HasCutRank U {0, 1} r01) (h12 : HasCutRank U {1, 2} r12) :
    regSquareCroftonSup (tensorProd W4 U) ≤
      regSquareCroftonSup W4 +
      (1 - Real.sqrt 2 / 2) * (∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
      (Real.sqrt 2 - 1) * (Real.log (r01 : ℝ) / Real.log 2 + Real.log (r12 : ℝ) / Real.log 2) := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact c76_regSquareCroftonPrice_W4_tensorProd_le U hU hr01 hr12 h01 h12

/-- **Theorem 3.2 (Exact Additivity of `W4 ⊗ U` for 1-Body Full-Dimension-Tight, 2-Body Cut-Rank-Tight `U`):**
For any nonzero 4-partite tensor `U` admitting cut-rank factorizations `r01 ≥ 1`, `r12 ≥ 1` whose
ambient 1-body-dimension and 2-body-cut-rank bound (`hU_tight`) is saturated by
`regSquareCroftonSup U`,
`regSquareCroftonSup (tensorProd W4 U) = regSquareCroftonSup W4 + regSquareCroftonSup U`,
extending additivity beyond the rank-tight locus since `W4` is strictly non-rank-tight. -/
theorem w4_tensorProd_add_of_rank_tight {dU : Fin 4 → ℕ}
    (U : Tensor 4 dU) (hU : U ≠ 0) {r01 r12 : ℕ} (hr01 : 1 ≤ r01) (hr12 : 1 ≤ r12)
    (h01 : HasCutRank U {0, 1} r01) (h12 : HasCutRank U {1, 2} r12)
    (hU_tight : (1 - Real.sqrt 2 / 2) * (∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
      (Real.sqrt 2 - 1) * (Real.log (r01 : ℝ) / Real.log 2 + Real.log (r12 : ℝ) / Real.log 2) ≤
      regSquareCroftonSup U) :
    regSquareCroftonSup (tensorProd W4 U) =
      regSquareCroftonSup W4 + regSquareCroftonSup U := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact c76_regSquareCroftonPrice_W4_tensorProd_add_of_rank_tight U hU hr01 hr12 h01 h12 hU_tight

/-- **Theorem 3.3 (Exact Direct-Sum Additivity on Crossing Bell Pairs `D02 ⊕ D13`):**
For the crossing diagonal Bell-pair tensors `D02` (dim `![2,1,2,1]`) and `D13` (dim `![1,2,1,2]`),
`regZeta (directSum D02 D13) = regZeta D02 + regZeta D13`. -/
theorem regZeta_D02_directSum_D13 :
    regZeta (directSum D02 D13) =
      regZeta D02 + regZeta D13 := by
  simp only [regZeta_eq_internal] at *
  exact c59_regZeta_D02_directSum_D13

/-- **Theorem 3.4 (Exact Direct-Sum Additivity on `D02q ⊕ D13q` for All `q ≥ 1`):**
For every `q ≥ 1`, `regZeta (directSum (D02q q) (D13q q)) = regZeta (D02q q) + regZeta (D13q q)`,
with exact values `regSquareCroftonSup (D02q q) = regSquareCroftonSup (D13q q) = √2 * log_2 q`
and `regSquareCroftonSup (directSum (D02q q) (D13q q)) = 2 + √2 * log_2 q`. -/
theorem regZeta_D02q_directSum_D13q (q : ℕ) (hq : 1 ≤ q) :
    regZeta (directSum (D02q q) (D13q q)) =
      regZeta (D02q q) + regZeta (D13q q) ∧
    regSquareCroftonSup (D02q q) =
      Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) ∧
    regSquareCroftonSup (D13q q) =
      Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) ∧
    regSquareCroftonSup (directSum (D02q q) (D13q q)) =
      2 + Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) := by
  simp only [regSquareCroftonSup_eq_internal, regZeta_eq_internal] at *
  exact c65_regZeta_D02q_directSum_D13q q hq

/-- **Theorem 3.5 (Non-Trivial Sub-Naive Upper Bound on `E01 ⊕ E12`):**
For the adjacent-edge Bell tensors `E01` (dim `![2,2,1,1]`) and `E12` (dim `![1,2,2,1]`),
`regSquareCroftonSup (directSum E01 E12) ≤ 9 * (1 - √2 / 2) + 2 * (3 * √2 / 2 - 2) * log_2 3`
(`≈ 3.020615`, `0.020615` bits above the numerical target `3.000000`). -/
theorem regCrofton_E01_directSum_E12_le :
    regSquareCroftonSup (directSum E01 E12) ≤
      9 * (1 - Real.sqrt 2 / 2) + 2 * (3 * Real.sqrt 2 / 2 - 2) * (Real.log 3 / Real.log 2) := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact c72_regSquareCroftonPrice_E01_directSum_E12_le

/-- **Theorem 3.6 (Strict Improvement Over Naive Cut-Rank Bound on `E01 ⊕ E12`):**
`regSquareCroftonSup (directSum E01 E12)` is strictly smaller than the naive cut-rank bound
`(1 - √2 / 2) * (3 + 2 * log_2 3) + 2 * (√2 - 1) * log_2 3`. -/
theorem regCrofton_E01_directSum_E12_lt_naive :
    regSquareCroftonSup (directSum E01 E12) <
      (1 - Real.sqrt 2 / 2) * (3 + 2 * (Real.log 3 / Real.log 2)) +
        2 * (Real.sqrt 2 - 1) * (Real.log 3 / Real.log 2) := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact c72_regPrice_E01_directSum_E12_lt_naive

/-- **Theorem 4.1 (Crofton-vs-Ryu–Takayanagi Min-Cut Comparison):**
(1) For every finite 4-boundary tensor network `N` with injective boundary map and nonzero
contraction `tnContract N`, both `squareCroftonSup (tnContract N)` and
`regSquareCroftonSup (tnContract N)` are bounded above by the Crofton-weighted RT min-cut area
`rtCroftonBound N hinj`, and `rtMinCutArea` minimizes `rtCutArea` over all homologous bulk cuts;
(2) The `AME43` tensor network (`ame43Net`) saturates this bound with exact value `2 * √2 * log_2 3`;
(3) The H-bridge bulk network (`hbridgeNet`) exhibits strict bulk bottleneck separation
`rtMinCutArea < rtCutArea (image bdry)` on cut `{0, 1}`. -/
theorem crofton_le_rt_mincut :
    (∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (hinj : Function.Injective N.bdry),
      tnContract N ≠ 0 →
      squareCroftonSup (tnContract N) ≤ rtCroftonBound N hinj ∧
      regSquareCroftonSup (tnContract N) ≤ rtCroftonBound N hinj ∧
      (∀ (L : Finset (Fin 4)) (A : Finset V), (∀ s, N.bdry s ∈ A ↔ s ∈ L) →
        rtMinCutArea N hinj L ≤ rtCutArea N A)) ∧
    (tnContract ame43Net = AME43 ∧
      squareCroftonSup (tnContract ame43Net) =
        rtCroftonBound ame43Net ame43Net_bdry_inj ∧
      regSquareCroftonSup (tnContract ame43Net) =
        rtCroftonBound ame43Net ame43Net_bdry_inj ∧
      rtCroftonBound ame43Net ame43Net_bdry_inj =
        2 * Real.sqrt 2 * (Real.log 3 / Real.log 2)) ∧
    (tnContract hbridgeNet ≠ 0 ∧
      rtMinCutArea hbridgeNet hbridgeNet_bdry_inj {0, 1} ≤ 1 ∧
      rtCutArea hbridgeNet (({0, 1} : Finset (Fin 4)).image hbridgeNet.bdry) = 2 ∧
      rtMinCutArea hbridgeNet hbridgeNet_bdry_inj {0, 1} <
        rtCutArea hbridgeNet (({0, 1} : Finset (Fin 4)).image hbridgeNet.bdry)) := by
  simp only [regSquareCroftonSup_eq_internal] at *
  exact qte_crofton_le_rt_mincut

/-- **Theorem 4.2 (General `ℝ^d` Euclidean Crofton Capacity):**
For any finite placement `x : Fin N → (Fin d → ℝ)`, finite direction set `dirs`, and nonnegative
weights `μ` on `dirs`, and for all nonzero tensors `T, U`: (1) the regularized limit
`regCroftonSupRd` exists, is bounded by `cutRankBoundRd`, and is power-homogeneous
(`k * regCroftonSupRd`); (2) `regCroftonSupRd` is superadditive on tensor products;
(3) `regCroftonSupRd` is exactly additive on tensor products of cut-rank-tight tensors;
(4) `regCroftonSupRd` is exactly additive on tensor products of full-dimension-tight tensors
(uses `∏_{s ∈ L} d(s)` rather than `min`; non-trivial on balanced-cut geometries such as `N = 2`
Bell pairs and collapses to `d = (1, ..., 1)` on convex `N ≥ 3` placements with positive singleton
weights); (5) on diagonal tensors `diagonal N q` (`q ≥ 1`), both single-copy and regularized values
equal `(∑_L croftonWeightRd x dirs μ L) * log_2 q`; (6) the unit-square discretization recovers
segment-normalized total mean width `2`. -/
theorem general_Rd_reg_additive {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) :
    (∀ {dim : Fin N → ℕ} {T : Tensor N dim}, T ≠ 0 →
      Filter.Tendsto (fun m : ℕ => croftonSupRd x dirs μ (tensorPowN T m) / (m : ℝ))
        Filter.atTop (nhds (regCroftonSupRd x dirs μ T)) ∧
      regCroftonSupRd x dirs μ T ≤ cutRankBoundRd x dirs μ T ∧
      ∀ k : ℕ, regCroftonSupRd x dirs μ (tensorPowN T k) =
        (k : ℝ) * regCroftonSupRd x dirs μ T) ∧
    (∀ {d₁ d₂ : Fin N → ℕ} {T : Tensor N d₁} {U : Tensor N d₂}, T ≠ 0 → U ≠ 0 →
      regCroftonSupRd x dirs μ T + regCroftonSupRd x dirs μ U ≤
        regCroftonSupRd x dirs μ (tensorProd T U)) ∧
    (∀ {d₁ d₂ : Fin N → ℕ} {T : Tensor N d₁} {U : Tensor N d₂}, T ≠ 0 → U ≠ 0 →
      regCroftonSupRd x dirs μ T = cutRankBoundRd x dirs μ T →
      regCroftonSupRd x dirs μ U = cutRankBoundRd x dirs μ U →
      regCroftonSupRd x dirs μ (tensorProd T U) =
        regCroftonSupRd x dirs μ T + regCroftonSupRd x dirs μ U) ∧
    (∀ {d₁ d₂ : Fin N → ℕ} {T : Tensor N d₁} {U : Tensor N d₂}, T ≠ 0 → U ≠ 0 →
      regCroftonSupRd x dirs μ T =
        ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
          (Real.log (Fintype.card ((s : L) → Fin (d₁ s.1)) : ℝ) / Real.log 2) →
      regCroftonSupRd x dirs μ U =
        ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
          (Real.log (Fintype.card ((s : L) → Fin (d₂ s.1)) : ℝ) / Real.log 2) →
      regCroftonSupRd x dirs μ (tensorProd T U) =
        regCroftonSupRd x dirs μ T + regCroftonSupRd x dirs μ U) ∧
    (∀ q : ℕ, 1 ≤ q →
      croftonSupRd x dirs μ (diagonal N q) =
        (∑ L : Finset (Fin N), croftonWeightRd x dirs μ L) * (Real.log (q : ℝ) / Real.log 2) ∧
      regCroftonSupRd x dirs μ (diagonal N q) =
        (∑ L : Finset (Fin N), croftonWeightRd x dirs μ L) * (Real.log (q : ℝ) / Real.log 2)) ∧
    (∑ L : Finset (Fin 4),
      croftonWeightRd unitSquarePts unitSquareDirs unitSquareMu L = 2) := by
  exact qte_general_Rd_reg_additive x dirs μ hμ

/-- **Theorem 4.3 (Laminar Zero-Gap & Single-Copy Additivity Benchmark):**
(1) On any single-cut weight `singleCutWeight k c` (`c ≥ 0`), EVERY nonzero 4-partite tensor `T`
has zero regularization gap (`weightedCutSup = regWeightedCutSup = weightedCutRankBound`) and
exact single-copy tensor-product additivity;
(2) On any nonnegative weight function `w` (`∀ L, 0 ≤ w L`) supported on the 5-cut laminar tree
`laminarTreeCuts`, every nonzero bipartite product tensor `bipartiteProd M01 M23` has zero
regularization gap (`weightedCutSup = regWeightedCutSup = weightedCutRankBound`) and exact
single-copy tensor-product additivity (note: `bipartiteProd M01 M23` also saturates the
crossing-cut unit-square bound at single copy, so Part (2) is an explicit SVD-whitening benchmark
rather than a laminar-vs.-crossing separation). -/
theorem laminar_zero_gap :
    (∀ {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (_hT : T ≠ 0) (k : Fin 4) (c : ℝ) (_hc : 0 ≤ c),
      weightedCutSup (singleCutWeight k c) T =
        weightedCutRankBound (singleCutWeight k c) T ∧
      regWeightedCutSup (singleCutWeight k c) T =
        weightedCutRankBound (singleCutWeight k c) T) ∧
    (∀ {d₁ d₂ : Fin 4 → ℕ} (T₁ : Tensor 4 d₁) (T₂ : Tensor 4 d₂)
        (_hT₁ : T₁ ≠ 0) (_hT₂ : T₂ ≠ 0) (k : Fin 4) (c : ℝ) (_hc : 0 ≤ c),
      weightedCutSup (singleCutWeight k c) (tensorProd T₁ T₂) =
        weightedCutSup (singleCutWeight k c) T₁ +
        weightedCutSup (singleCutWeight k c) T₂) ∧
    (∀ {dim : Fin 4 → ℕ} (M01 : Matrix (Fin (dim 0)) (Fin (dim 1)) ℂ)
        (M23 : Matrix (Fin (dim 2)) (Fin (dim 3)) ℂ)
        (_h01 : M01 ≠ 0) (_h23 : M23 ≠ 0) (w : Finset (Fin 4) → ℝ)
        (_hw : ∀ L, 0 ≤ w L) (_hsupp : ∀ L, L ∉ laminarTreeCuts → w L = 0),
      weightedCutSup w (bipartiteProd M01 M23) =
        weightedCutRankBound w (bipartiteProd M01 M23) ∧
      regWeightedCutSup w (bipartiteProd M01 M23) =
        weightedCutRankBound w (bipartiteProd M01 M23)) ∧
    (∀ {d₁ d₂ : Fin 4 → ℕ}
        (M01 : Matrix (Fin (d₁ 0)) (Fin (d₁ 1)) ℂ) (M23 : Matrix (Fin (d₁ 2)) (Fin (d₁ 3)) ℂ)
        (N01 : Matrix (Fin (d₂ 0)) (Fin (d₂ 1)) ℂ) (N23 : Matrix (Fin (d₂ 2)) (Fin (d₂ 3)) ℂ)
        (_hM01 : M01 ≠ 0) (_hM23 : M23 ≠ 0) (_hN01 : N01 ≠ 0) (_hN23 : N23 ≠ 0)
        (w : Finset (Fin 4) → ℝ) (_hw : ∀ L, 0 ≤ w L)
        (_hsupp : ∀ L, L ∉ laminarTreeCuts → w L = 0),
      weightedCutSup w (tensorProd (bipartiteProd M01 M23) (bipartiteProd N01 N23)) =
        weightedCutSup w (bipartiteProd M01 M23) +
        weightedCutSup w (bipartiteProd N01 N23)) := by
  exact qte_laminar_zero_gap

end QTE
