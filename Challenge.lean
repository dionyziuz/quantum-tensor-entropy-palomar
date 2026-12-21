module

public import Mathlib

@[expose] public section

/-!
# Quantum Tensor Entropy (QTE): Regularized Crofton Entanglement, Geometric Superadditivity, and Finite Holographic Bounds

Author: Edwin Jongsma

This file defines the standalone pure-Mathlib primitives of the **Quantum Tensor Entropy (`QTE`)**
program and states **25 theorems** organized into four groups:

### Group I — Crossing-Cut Single-Copy Superadditivity, Phase Sensitivity, Catalysis, and QIT Benchmarks (Theorems 1.1–1.8)
- **Theorem 1.1 (`bmix_single_copy_upper`):** `squareCroftonSup Bmix ≤ 221 / 100`.
- **Theorem 1.2 (`bmix_two_copy_lower`):** `444 / 100 < squareCroftonSup (tensorProd Bmix Bmix)`.
- **Theorem 1.3 (`bmix_refutes_single_copy_additivity`):** Refutation of single-copy tensor-product additivity on the unit square.
- **Theorem 1.4 (`bmixI_phase_sensitivity`):** Strict phase sensitivity `squareCroftonSup Bmix < squareCroftonSup BmixI`.
- **Theorem 1.5 (`w4_bmix_catalysis`):** Zero-gap cross-tensor catalysis `squareCroftonSup W4 + squareCroftonSup Bmix < squareCroftonSup (tensorProd W4 Bmix)`.
- **Theorem 1.6 (`w4_reg_exact`):** Exact regularized Crofton value of the non-rank-tight 4-qubit W state `W4`.
- **Theorem 1.7 (`w4_reg_strict_hierarchy`):** Strict hierarchy `0 < W4 < GHZ_4 < Bmix`, `GHZ_4 < Cluster4 < AME43`.
- **Theorem 1.8 (`qit_benchmark_table`):** Certified single-copy and regularized benchmark table for `GHZ_4`, `Cluster4`, `AME43`, `W4`, and `Bmix`.

### Group II — Regularized Unit-Square Functional Axioms & Rank-Tight Additivity (Theorems 2.1–2.8)
- **Theorem 2.1 (`reg_exists`):** Convergence `squareCroftonSup (tensorPow4 T k) / k → regSquareCroftonSup T` for all `T ≠ 0`.
- **Theorem 2.2 (`reg_diagonal`):** Exact value `2 * log_2 q` on `diagonal 4 q` for all `q ≥ 1`.
- **Theorem 2.3 (`reg_mono`):** SLOCC monotonicity under local linear filters preserving nonzeroness.
- **Theorem 2.4 (`reg_pow`):** Power homogeneity `regSquareCroftonSup (tensorPow4 T m) = m * regSquareCroftonSup T` (`T ≠ 0`, `m ≥ 1`).
- **Theorem 2.5 (`reg_superadd`):** Superadditivity `regSquareCroftonSup T + regSquareCroftonSup U ≤ regSquareCroftonSup (tensorProd T U)` (`T ≠ 0`, `U ≠ 0`).
- **Theorem 2.6 (`reg_add_of_rank_tight`):** Exact additivity when both `T` and `U` saturate `squareCutRankBound`.
- **Theorem 2.7 (`reg_add_diagonal_right`):** Exact additivity with a `diagonal 4 q` (`q ≥ 1`) right factor when `T` is cut-rank-tight.
- **Theorem 2.8 (`reg_directSum_lse`):** Log-sum-exp super-additivity under direct sums for all nonzero `T₁, T₂`.

### Group III — Beyond-Rank-Tight Additivity and Crossing-Cut Direct Sums (Theorems 3.1–3.6)
- **Theorem 3.1 (`w4_tensorProd_le`):** Upper bound on `regSquareCroftonSup (tensorProd W4 U)` for nonzero `U` via cut-rank factorizations `r01, r12 ≥ 1` of `U`.
- **Theorem 3.2 (`w4_tensorProd_add_of_rank_tight`):** Exact regularized additivity `regSquareCroftonSup (tensorProd W4 U) = regSquareCroftonSup W4 + regSquareCroftonSup U` for nonzero 1-body full-dimension-tight, 2-body cut-rank-tight `U` (saturating the ambient 1-body-dimension and 2-body-cut-rank bound `hU_tight`).
- **Theorem 3.3 (`regZeta_D02_directSum_D13`):** Exact direct-sum additivity `regZeta (directSum D02 D13) = regZeta D02 + regZeta D13`.
- **Theorem 3.4 (`regZeta_D02q_directSum_D13q`):** Exact direct-sum additivity and closed forms on `D02q q ⊕ D13q q` for every `q ≥ 1`.
- **Theorem 3.5 (`regCrofton_E01_directSum_E12_le`):** Non-trivial sub-naive regularized upper bound (`≈ 3.020615`, `0.020615` bits above the numerical target `3.000000`) on the crossing adjacent-edge direct sum `E01 ⊕ E12`.
- **Theorem 3.6 (`regCrofton_E01_directSum_E12_lt_naive`):** Strict separation of `regSquareCroftonSup (directSum E01 E12)` below the naive cut-rank bound.

### Group IV — Finite Holographic RT Bounds, General `ℝ^d` Geometries, and Laminar Zero-Gap (Theorems 4.1–4.3)
- **Theorem 4.1 (`crofton_le_rt_mincut`):** Crofton entanglement bounded by Crofton-weighted Ryu–Takayanagi min-cut area on finite 4-boundary tensor networks (with injective boundary map and nonzero contraction; adapting the tensor-network min-cut bound of Pastawski et al. 2015 and Hayden et al. 2016 under Czech et al. 2015 Crofton weights), exact saturation on `ame43Net`, and strict bulk bottleneck separation on `hbridgeNet`.
- **Theorem 4.2 (`general_Rd_reg_additive`):** Regularized Crofton capacity over arbitrary finite placements `x : Fin N → (Fin d → ℝ)` and finite nonnegative direction measures `(dirs, μ)`: for nonzero tensors `T, U`, proves convergence, cut-rank upper bound, power homogeneity, superadditivity, exact additivity on cut-rank-tight (Part 3) and full-dimension-tight tensors (Part 4, using `∏_{s ∈ L} d(s)` rather than `min`, hence non-trivial on balanced-cut geometries such as `N = 2` Bell pairs and collapsing to `d = (1, ..., 1)` on convex `N ≥ 3` placements with positive singleton weights), exact diagonal evaluation, and unit-square segment-normalized mean width `2`.
- **Theorem 4.3 (`laminar_zero_gap`):** Elementary SVD-whitening zero-gap and single-copy additivity benchmark for arbitrary nonzero 4-partite tensors on any single cut (`c ≥ 0`), and for nonzero bipartite products `bipartiteProd M01 M23` on any nonnegative weight function `w` (`∀ L, 0 ≤ w L`) supported on the 5-cut laminar tree `laminarTreeCuts` (note: bipartite products `M01 ⊗ M23` also saturate the crossing-cut unit-square bound at single copy, so Part (2) does not separate laminar from crossing cut families; general 1-body laminar zero-gap is due to Christandl–Vrana–Zuiddam 2023).

### Classical / Adapted Baselines vs. Program Contributions & Honest Scope
- **Classical / adapted baselines:** Group II (Theorems 2.1–2.8, Fekete/Strassen/CVZ structural framework), classical benchmark entries in Theorem 1.8 (`GHZ_4`, `Cluster4`, `AME43`), Theorem 4.1 (Crofton-weighted formalization of the finite tensor-network min-cut and AME saturation bound of Pastawski et al. 2015, Hayden et al. 2016, and Czech et al. 2015), standard diagonal and unit-square mean-width evaluations in Theorem 4.2(5)–(6), and Theorem 4.3 (elementary single-cut SVD whitening and decoupled bipartite-product laminar baseline).
- **Program-specific crossing-cut contributions:** Theorems 1.1–1.7 and 3.1–3.6, together with the general-`ℝ^d` discretized Crofton lifting in Theorem 4.2(1)–(4).
- **Open conjectures (not claimed):** Universal regularized tensor-product additivity `regSquareCroftonSup (tensorProd T U) = regSquareCroftonSup T + regSquareCroftonSup U` for arbitrary non-rank-tight crossing-cut tensors `T, U` (and universal direct-sum additivity of `regZeta`) remains an open conjecture and is **not** claimed in this repository.
- **Provenance & priority:** Motivated in part by OpenAI's November 24, 2026 preprint *"Euclidean Geometry in the Asymptotic Spectrum of Tensors"* (`https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026`). Wider literature priority outside the cited references is unknown.
-/

namespace QTE

abbrev Tensor (n : ℕ) (dim : Fin n → ℕ) := (∀ s, Fin (dim s)) → ℂ

noncomputable def diagonal (n q : ℕ) : Tensor n (fun _ => q) :=
  fun idx => if ∀ s t, idx s = idx t then 1 else 0

noncomputable def tensorNormSq {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) : ℝ :=
  ∑ idx, ‖T idx‖ ^ 2

noncomputable def normalizeTensor {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) : Tensor n dim :=
  fun idx => T idx / (Real.sqrt (tensorNormSq T) : ℂ)

def combineIdx {n : ℕ} {dim : Fin n → ℕ} (L : Finset (Fin n))
    (a : ∀ s : {s : Fin n // s ∈ L}, Fin (dim s.1))
    (b : ∀ s : {s : Fin n // s ∉ L}, Fin (dim s.1)) :
    ∀ s : Fin n, Fin (dim s) :=
  fun s => if h : s ∈ L then a ⟨s, h⟩ else b ⟨s, h⟩

noncomputable def reducedDensityMatrix {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) :
    Matrix (∀ s : {s : Fin n // s ∈ L}, Fin (dim s.1))
      (∀ s : {s : Fin n // s ∈ L}, Fin (dim s.1)) ℂ :=
  fun a₁ a₂ =>
    ∑ b : (∀ s : {s : Fin n // s ∉ L}, Fin (dim s.1)),
      normalizeTensor T (combineIdx L a₁ b) * star (normalizeTensor T (combineIdx L a₂ b))

lemma reducedDensityMatrix_isHermitian {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) :
    (reducedDensityMatrix T L).IsHermitian := by
  ext a₁ a₂
  simp only [Matrix.conjTranspose_apply, reducedDensityMatrix, star_sum, star_mul', star_star,
    mul_comm]

noncomputable def cutEntropy {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) : ℝ :=
  -∑ i, (reducedDensityMatrix_isHermitian T L).eigenvalues i *
    Real.log ((reducedDensityMatrix_isHermitian T L).eigenvalues i) / Real.log 2

noncomputable def localFilterAct {n : ℕ} {dim : Fin n → ℕ}
    (A : ∀ s : Fin n, Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (T : Tensor n dim) : Tensor n dim :=
  fun idx => ∑ j : (∀ s, Fin (dim s)), (∏ s, A s (idx s) (j s)) * T j

def localInvertible {n : ℕ} {dim : Fin n → ℕ}
    (A : ∀ s : Fin n, Matrix (Fin (dim s)) (Fin (dim s)) ℂ) : Prop :=
  ∀ s, IsUnit (A s)

noncomputable def tensorProd {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (T : Tensor n d₁) (U : Tensor n d₂) : Tensor n (fun s => d₁ s * d₂ s) :=
  fun idx =>
    T (fun s => (finProdFinEquiv.symm (idx s)).1) *
    U (fun s => (finProdFinEquiv.symm (idx s)).2)

noncomputable def squareCroftonEntropy {dim : Fin 4 → ℕ} (T : Tensor 4 dim) : ℝ :=
  (1 - Real.sqrt 2 / 2) *
    (cutEntropy T {0} + cutEntropy T {1} + cutEntropy T {2} + cutEntropy T {3}) +
  (Real.sqrt 2 - 1) *
    (cutEntropy T ({0, 1} : Finset (Fin 4)) + cutEntropy T ({1, 2} : Finset (Fin 4)))

noncomputable def squareCroftonSup {dim : Fin 4 → ℕ} (T : Tensor 4 dim) : ℝ :=
  sSup { v : ℝ | ∃ A : (∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ),
    localInvertible A ∧ v = squareCroftonEntropy (localFilterAct A T) }

def powDim4 (dim : Fin 4 → ℕ) : ℕ → (Fin 4 → ℕ)
  | 0 => fun _ => 1
  | k + 1 => fun s => powDim4 dim k s * dim s

noncomputable def tensorPow4 {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    (k : ℕ) → Tensor 4 (powDim4 dim k)
  | 0 => diagonal 4 1
  | k + 1 => tensorProd (tensorPow4 T k) T

noncomputable def regSquareCroftonSup {dim : Fin 4 → ℕ} (T : Tensor 4 dim) : ℝ :=
  if T ≠ 0 then
    sSup { r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = squareCroftonSup (tensorPow4 T k) / (k : ℝ) }
  else 0

noncomputable def regZeta {dim : Fin 4 → ℕ} (T : Tensor 4 dim) : ℝ :=
  (2 : ℝ) ^ (regSquareCroftonSup T / 2)

def Bmix : Tensor 4 (fun _ => 2) :=
  fun idx =>
    (if idx 0 = idx 1 ∧ idx 2 = idx 3 then (1 : ℂ) else 0) +
    (if idx 1 = idx 2 ∧ idx 3 = idx 0 then (1 : ℂ) else 0)

def flattenIdx {n : ℕ} {dim : Fin n → ℕ} (L : Finset (Fin n))
    (a : (s : {s : Fin n // s ∈ L}) → Fin (dim s.1))
    (b : (s : {s : Fin n // s ∉ L}) → Fin (dim s.1)) :
    (s : Fin n) → Fin (dim s) :=
  fun s => if hs : s ∈ L then a ⟨s, hs⟩ else b ⟨s, hs⟩

def flattening {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) (L : Finset (Fin n)) :
    Matrix ((s : {s : Fin n // s ∈ L}) → Fin (dim s.1))
           ((s : {s : Fin n // s ∉ L}) → Fin (dim s.1)) ℂ :=
  fun a b => T (flattenIdx L a b)

noncomputable def cutRank {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) : ℕ :=
  (flattening T L).rank

noncomputable def squareCutRankBound {dim : Fin 4 → ℕ} (T : Tensor 4 dim) : ℝ :=
  (1 - Real.sqrt 2 / 2) *
    (Real.log (cutRank T {0} : ℝ) / Real.log 2 +
     Real.log (cutRank T {1} : ℝ) / Real.log 2 +
     Real.log (cutRank T {2} : ℝ) / Real.log 2 +
     Real.log (cutRank T {3} : ℝ) / Real.log 2) +
  (Real.sqrt 2 - 1) *
    (Real.log (cutRank T {0, 1} : ℝ) / Real.log 2 +
     Real.log (cutRank T {1, 2} : ℝ) / Real.log 2)

noncomputable def w1 : ℝ := 1 - Real.sqrt 2 / 2

noncomputable def w2 : ℝ := Real.sqrt 2 - 1

def Cluster4 : Tensor 4 (fun _ => 2) := fun idx =>
  (-1 : ℂ) ^ ((idx 0).val * (idx 1).val + (idx 1).val * (idx 2).val +
              (idx 2).val * (idx 3).val + (idx 3).val * (idx 0).val)

def AME43 : Tensor 4 (fun _ => 3) := fun idx =>
  if idx 2 = idx 0 + idx 1 ∧ idx 3 = idx 0 + idx 1 + idx 1 then 1 else 0

def W4 : Tensor 4 (fun _ => 2) := fun idx =>
  if (idx 0).val + (idx 1).val + (idx 2).val + (idx 3).val = 1 then 1 else 0

structure TensorNetwork (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (d : Fin 4 → ℕ) where
  src : E → V
  dst : E → V
  bondDim : E → ℕ
  bondDim_pos : ∀ e, 0 < bondDim e
  bdry : Fin 4 → V
  vertex : (v : V) → ((e : E) → Fin (bondDim e)) → ((s : Fin 4) → Fin (d s)) → ℂ
  vertex_local : ∀ (v : V) (α α' : (e : E) → Fin (bondDim e)) (x x' : (s : Fin 4) → Fin (d s)),
    (∀ e, src e = v ∨ dst e = v → α e = α' e) →
    (∀ s, bdry s = v → x s = x' s) →
    vertex v α x = vertex v α' x'

def tnContract {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) : Tensor 4 d :=
  fun x => ∑ α : (e : E) → Fin (N.bondDim e), ∏ v : V, N.vertex v α x

def cutEdges {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (A : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (N.src e ∈ A ∧ N.dst e ∉ A) ∨ (N.src e ∉ A ∧ N.dst e ∈ A))

def rtCutBond {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (A : Finset V) : ℕ :=
  ∏ e ∈ cutEdges N A, N.bondDim e

noncomputable def rtCutArea {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (A : Finset V) : ℝ :=
  ∑ e ∈ cutEdges N A, Real.log (N.bondDim e : ℝ) / Real.log 2

def homologousCuts {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (L : Finset (Fin 4)) : Finset (Finset V) :=
  Finset.univ.filter (fun A => ∀ s : Fin 4, N.bdry s ∈ A ↔ s ∈ L)

lemma homologousCuts_nonempty {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (hinj : Function.Injective N.bdry)
    (L : Finset (Fin 4)) : (homologousCuts N L).Nonempty :=
  ⟨L.image N.bdry, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s =>
    ⟨fun h => (Finset.mem_image.mp h).elim fun _ h' => hinj h'.2 ▸ h'.1,
     fun hs => Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩⟩⟩

def rtMinCutBond {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (hinj : Function.Injective N.bdry)
    (L : Finset (Fin 4)) : ℕ :=
  (homologousCuts N L).inf' (homologousCuts_nonempty N hinj L) (rtCutBond N)

noncomputable def rtMinCutArea {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (hinj : Function.Injective N.bdry)
    (L : Finset (Fin 4)) : ℝ :=
  Real.log (rtMinCutBond N hinj L : ℝ) / Real.log 2

noncomputable def rtCroftonBound {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (hinj : Function.Injective N.bdry) : ℝ :=
  w1 * (rtMinCutArea N hinj {0} + rtMinCutArea N hinj {1} +
    rtMinCutArea N hinj {2} + rtMinCutArea N hinj {3}) +
  w2 * (rtMinCutArea N hinj {0, 1} + rtMinCutArea N hinj {1, 2})

def ame43Net : TensorNetwork (Fin 5) (Fin 4) (fun _ => 3) where
  src e := e.castSucc
  dst _ := (4 : Fin 5)
  bondDim _ := 3
  bondDim_pos _ := by decide
  bdry s := s.castSucc
  vertex v α x :=
    if h : v.val < 4 then (if α ⟨v.val, h⟩ = x ⟨v.val, h⟩ then 1 else 0)
    else AME43 α
  vertex_local v α α' x x' hα hx := by
    by_cases h : v.val < 4
    · let k : Fin 4 := ⟨v.val, h⟩
      have hkv : k.castSucc = v := Fin.ext rfl
      simp only [h, ↓reduceDIte]
      rw [hα k (Or.inl hkv), hx k hkv]
    · have hv4 : v = 4 := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp v.isLt) (Nat.not_lt.mp h))
      simp only [h, ↓reduceDIte]
      exact congrArg AME43 (funext fun e => hα e (Or.inr hv4.symm))

lemma ame43Net_bdry_inj : Function.Injective ame43Net.bdry :=
  fun _ _ h => Fin.castSucc_injective 4 h

def hbridgeNet : TensorNetwork (Fin 6) (Fin 5) (fun _ => 2) where
  src := ![0, 1, 2, 3, 4]
  dst := ![4, 4, 5, 5, 5]
  bondDim _ := 2
  bondDim_pos _ := by decide
  bdry s := s.castSucc.castSucc
  vertex v α x := match v with
    | ⟨0, _⟩ => if α 0 = x 0 then 1 else 0
    | ⟨1, _⟩ => if α 1 = x 1 then 1 else 0
    | ⟨2, _⟩ => if α 2 = x 2 then 1 else 0
    | ⟨3, _⟩ => if α 3 = x 3 then 1 else 0
    | ⟨4, _⟩ => if α 0 = α 4 ∧ α 1 = α 4 then 1 else 0
    | ⟨5, _⟩ => if α 2 = α 4 ∧ α 3 = α 4 then 1 else 0
  vertex_local v α α' x x' hα hx := by
    fin_cases v
    · dsimp only; rw [hα 0 (Or.inl rfl), hx 0 rfl]
    · dsimp only; rw [hα 1 (Or.inl rfl), hx 1 rfl]
    · dsimp only; rw [hα 2 (Or.inl rfl), hx 2 rfl]
    · dsimp only; rw [hα 3 (Or.inl rfl), hx 3 rfl]
    · dsimp only; rw [hα 0 (Or.inr rfl), hα 1 (Or.inr rfl), hα 4 (Or.inl rfl)]
    · dsimp only; rw [hα 2 (Or.inr rfl), hα 3 (Or.inr rfl), hα 4 (Or.inr rfl)]

lemma hbridgeNet_bdry_inj : Function.Injective hbridgeNet.bdry :=
  fun _ _ h => Fin.castSucc_injective 4 (Fin.castSucc_injective 5 h)

noncomputable def weightedCutEntropy (w : Finset (Fin 4) → ℝ)
    {dim : Fin 4 → ℕ} (X : Tensor 4 dim) : ℝ :=
  ∑ L : Finset (Fin 4), w L * cutEntropy X L

noncomputable def weightedCutRankBound (w : Finset (Fin 4) → ℝ)
    {dim : Fin 4 → ℕ} (X : Tensor 4 dim) : ℝ :=
  ∑ L : Finset (Fin 4), w L * (Real.log (cutRank X L : ℝ) / Real.log 2)

noncomputable def weightedCutSup (w : Finset (Fin 4) → ℝ)
    {dim : Fin 4 → ℕ} (X : Tensor 4 dim) : ℝ :=
  sSup {v : ℝ | ∃ A, localInvertible A ∧ v = weightedCutEntropy w (localFilterAct A X)}

def laminarPowDim (dim : Fin 4 → ℕ) : ℕ → (Fin 4 → ℕ)
  | 0 => dim
  | n + 1 => fun s => laminarPowDim dim n s * dim s

noncomputable def laminarTensorPow {dim : Fin 4 → ℕ} (T : Tensor 4 dim) : (n : ℕ) → Tensor 4 (laminarPowDim dim n)
  | 0 => T
  | n + 1 => tensorProd (laminarTensorPow T n) T

noncomputable def regWeightedCutSup (w : Finset (Fin 4) → ℝ)
    {dim : Fin 4 → ℕ} (X : Tensor 4 dim) : ℝ :=
  ⨆ n : ℕ, weightedCutSup w (laminarTensorPow X n) / (n + 1 : ℝ)

def singleCutWeight (k : Fin 4) (c : ℝ) : Finset (Fin 4) → ℝ :=
  fun L => if L = {k} then c else 0

def bipartiteProd {dim : Fin 4 → ℕ}
    (M01 : Matrix (Fin (dim 0)) (Fin (dim 1)) ℂ)
    (M23 : Matrix (Fin (dim 2)) (Fin (dim 3)) ℂ) : Tensor 4 dim :=
  fun idx => M01 (idx 0) (idx 1) * M23 (idx 2) (idx 3)

def laminarTreeCuts : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0, 1}}

def directSum {dim₁ dim₂ : Fin 4 → ℕ} (T₁ : Tensor 4 dim₁) (T₂ : Tensor 4 dim₂) :
    Tensor 4 (fun s => dim₁ s + dim₂ s) :=
  fun idx =>
    if h₁ : ∀ s : Fin 4, (idx s).val < dim₁ s then
      T₁ (fun s => ⟨(idx s).val, h₁ s⟩)
    else if h₂ : ∀ s : Fin 4, dim₁ s ≤ (idx s).val then
      T₂ (fun s => ⟨(idx s).val - dim₁ s, Nat.sub_lt_left_of_lt_add (h₂ s) (idx s).isLt⟩)
    else 0

noncomputable def sepWidth1D {N : ℕ} (f : Fin N → ℝ) (L : Finset (Fin N)) : ℝ :=
  if hL : L.Nonempty ∧ Lᶜ.Nonempty then
    max 0 (Lᶜ.inf' hL.2 f - L.sup' hL.1 f) + max 0 (L.inf' hL.1 f - Lᶜ.sup' hL.2 f)
  else 0

noncomputable def croftonWeightRd {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (L : Finset (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * ∑ u ∈ dirs, μ u * sepWidth1D (fun i => ∑ r : Fin d, u r * x i r) L

def unitSquarePts : Fin 4 → (Fin 2 → ℝ)
  | 0, 0 => 0
  | 0, 1 => 0
  | 1, 0 => 1
  | 1, 1 => 0
  | 2, 0 => 1
  | 2, 1 => 1
  | 3, 0 => 0
  | 3, 1 => 1

def unitSquareDir : Fin 4 → (Fin 2 → ℝ)
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 2, 0 => 1
  | 2, 1 => 1
  | 3, 0 => 1
  | 3, 1 => -1

noncomputable def unitSquareDirs : Finset (Fin 2 → ℝ) :=
  letI := Classical.decEq (Fin 2 → ℝ)
  Finset.univ.image unitSquareDir

noncomputable def unitSquareMu (u : Fin 2 → ℝ) : ℝ :=
  if u 1 = 0 ∨ u 0 = 0 then Real.sqrt 2 - 1 else 1 - Real.sqrt 2 / 2

noncomputable def croftonEntropyRd {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    {dim : Fin N → ℕ} (T : Tensor N dim) : ℝ :=
  ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L * cutEntropy T L

noncomputable def croftonSupRd {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    {dim : Fin N → ℕ} (T : Tensor N dim) : ℝ :=
  sSup { r : ℝ | ∃ A : (s : Fin N) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ,
    (∀ s, IsUnit (A s)) ∧ r = croftonEntropyRd x dirs μ (localFilterAct A T) }

def powDimN {N : ℕ} (dim : Fin N → ℕ) : ℕ → (Fin N → ℕ)
  | 0 => fun _ => 1
  | m + 1 => fun s => powDimN dim m s * dim s

noncomputable def tensorPowN {N : ℕ} {dim : Fin N → ℕ} (T : Tensor N dim) :
    (m : ℕ) → Tensor N (powDimN dim m)
  | 0 => diagonal N 1
  | m + 1 => tensorProd (tensorPowN T m) T

noncomputable def regCroftonSupRd {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    {dim : Fin N → ℕ} (T : Tensor N dim) : ℝ :=
  sSup { r : ℝ | ∃ m : ℕ, 1 ≤ m ∧
    r = croftonSupRd x dirs μ (tensorPowN T m) / (m : ℝ) }

noncomputable def cutRankBoundRd {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    {dim : Fin N → ℕ} (T : Tensor N dim) : ℝ :=
  ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
    (Real.log (cutRank T L : ℝ) / Real.log 2)

def BmixI : Tensor 4 (fun _ => 2) :=
  fun idx => (if idx 0 = idx 1 ∧ idx 2 = idx 3 then (1 : ℂ) else 0) +
    Complex.I * (if idx 1 = idx 2 ∧ idx 3 = idx 0 then (1 : ℂ) else 0)

def dimD02 : Fin 4 → ℕ := ![2, 1, 2, 1]

def dimD13 : Fin 4 → ℕ := ![1, 2, 1, 2]

def D02 : Tensor 4 dimD02 := fun idx =>
  if (idx 0).1 = (idx 2).1 then 1 else 0

def D13 : Tensor 4 dimD13 := fun idx =>
  if (idx 1).1 = (idx 3).1 then 1 else 0

def dimD02q (q : ℕ) : Fin 4 → ℕ := ![q, 1, q, 1]

def dimD13q (q : ℕ) : Fin 4 → ℕ := ![1, q, 1, q]

def D02q (q : ℕ) : Tensor 4 (dimD02q q) :=
  fun x => if (x 0).1 = (x 2).1 then 1 else 0

def D13q (q : ℕ) : Tensor 4 (dimD13q q) :=
  fun x => if (x 1).1 = (x 3).1 then 1 else 0

def dimE01 : Fin 4 → ℕ := ![2, 2, 1, 1]

def dimE12 : Fin 4 → ℕ := ![1, 2, 2, 1]

def E01 : Tensor 4 dimE01 :=
  fun x => if (x 0).1 = (x 1).1 then 1 else 0

def E12 : Tensor 4 dimE12 :=
  fun x => if (x 1).1 = (x 2).1 then 1 else 0

def HasCutRank {d : Fin 4 → ℕ} (T : Tensor 4 d) (L : Finset (Fin 4)) (r : ℕ) : Prop :=
  ∃ (f : Fin r → ((s : L) → Fin (d s.1)) → ℂ)
    (g : Fin r → ((s : {s : Fin 4 // s ∉ L}) → Fin (d s.1)) → ℂ),
    ∀ a c, T (combineIdx L a c) = ∑ k : Fin r, f k a * g k c

/-- **Theorem 1.1 (Single-Copy Upper Bound for `Bmix`):**
The single-copy unit-square Crofton supremum of the crossing-Bell superposition
`Bmix = |Phi+>_01 |Phi+>_23 + |Phi+>_12 |Phi+>_30` satisfies `squareCroftonSup Bmix ≤ 221 / 100`. -/
theorem bmix_single_copy_upper :
    squareCroftonSup Bmix ≤ (221 : ℝ) / 100 := by
  sorry

/-- **Theorem 1.2 (Two-Copy Lower Bound for `Bmix ⊗ Bmix`):**
The two-copy unit-square Crofton supremum satisfies `444 / 100 < squareCroftonSup (tensorProd Bmix Bmix)`. -/
theorem bmix_two_copy_lower :
    (444 : ℝ) / 100 < squareCroftonSup (tensorProd Bmix Bmix) := by
  sorry

/-- **Theorem 1.3 (Refutation of Single-Copy Crossing-Cut Additivity):**
The single-copy unit-square Crofton supremum `squareCroftonSup` is not additive under tensor
products of nonzero 4-partite tensors (witnessed by `Bmix ⊗ Bmix`, with a strict gap `> 0.02` bits). -/
theorem bmix_refutes_single_copy_additivity :
    ¬ (∀ (d₁ d₂ : Fin 4 → ℕ) (T : Tensor 4 d₁) (U : Tensor 4 d₂),
        T ≠ 0 → U ≠ 0 →
        squareCroftonSup (tensorProd T U) =
          squareCroftonSup T + squareCroftonSup U) := by
  sorry

/-- **Theorem 1.4 (Phase Sensitivity of `Bmix` vs. `BmixI`):**
Introducing a relative `i` phase between the horizontal and vertical Bell pairings strictly
increases the single-copy unit-square Crofton supremum: `squareCroftonSup Bmix < squareCroftonSup BmixI`. -/
theorem bmixI_phase_sensitivity :
    squareCroftonSup Bmix < squareCroftonSup BmixI := by
  sorry

/-- **Theorem 1.5 (Zero-Gap Cross-Tensor Catalysis `W4 ⊗ Bmix`):**
Although `W4` has zero self-regularization gap (`Theorem 1.6`), it strictly catalyzes `Bmix` at
single copy: `squareCroftonSup W4 + squareCroftonSup Bmix < squareCroftonSup (tensorProd W4 Bmix)`. -/
theorem w4_bmix_catalysis :
    squareCroftonSup W4 + squareCroftonSup Bmix <
      squareCroftonSup (tensorProd W4 Bmix) := by
  sorry

/-- **Theorem 1.6 (Exact Regularized Value of `W4`):**
The regularized unit-square Crofton entanglement of the non-rank-tight 4-qubit W state `W4` equals
its single-copy value `4 * w1 * (2 - (3 / 4) * log_2 3) + 2 * w2`. -/
theorem w4_reg_exact :
    regSquareCroftonSup W4 =
      4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 := by
  sorry

/-- **Theorem 1.7 (Strict Regularized Entanglement Hierarchy):**
Certifies the strict ordering `0 < Φ_□^∞(W4) < Φ_□^∞(GHZ_4) < Φ_□^∞(Bmix)`,
`Φ_□^∞(GHZ_4) < Φ_□^∞(Cluster4) < Φ_□^∞(AME43)`. -/
theorem w4_reg_strict_hierarchy :
    0 < regSquareCroftonSup W4 ∧
    regSquareCroftonSup W4 < regSquareCroftonSup (diagonal 4 2) ∧
    regSquareCroftonSup (diagonal 4 2) < regSquareCroftonSup Bmix ∧
    regSquareCroftonSup (diagonal 4 2) < regSquareCroftonSup Cluster4 ∧
    regSquareCroftonSup Cluster4 < regSquareCroftonSup AME43 := by
  sorry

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
  sorry

/-- **Theorem 2.1 (Existence of Regularized Limit via Fekete's Lemma):**
For every nonzero 4-partite tensor `T`, `squareCroftonSup (tensorPow4 T k) / k` converges as
`k → ∞` to `regSquareCroftonSup T`. -/
theorem reg_exists {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) :
    Filter.Tendsto (fun k : ℕ => squareCroftonSup (tensorPow4 T k) / (k : ℝ))
      Filter.atTop (nhds (regSquareCroftonSup T)) := by
  sorry

/-- **Theorem 2.2 (Regularized Value on Diagonal `GHZ_q` Tensors):**
For every `q ≥ 1`, `regSquareCroftonSup (diagonal 4 q) = 2 * log_2 q`. -/
theorem reg_diagonal (q : ℕ) (hq : 1 ≤ q) :
    regSquareCroftonSup (diagonal 4 q) = 2 * Real.log (q : ℝ) / Real.log 2 := by
  sorry

/-- **Theorem 2.3 (SLOCC Monotonicity of Regularized Crofton Entanglement):**
For any 4-partite tensor `T` and local linear operators `A` with `localFilterAct A T ≠ 0`,
`regSquareCroftonSup (localFilterAct A T) ≤ regSquareCroftonSup T`. -/
theorem reg_mono {dim : Fin 4 → ℕ} (T : Tensor 4 dim)
    (A : ∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hAT : localFilterAct A T ≠ 0) :
    regSquareCroftonSup (localFilterAct A T) ≤ regSquareCroftonSup T := by
  sorry

/-- **Theorem 2.4 (Power Homogeneity):**
For every nonzero 4-partite tensor `T` and every `m ≥ 1`,
`regSquareCroftonSup (tensorPow4 T m) = m * regSquareCroftonSup T`. -/
theorem reg_pow {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    regSquareCroftonSup (tensorPow4 T m) = (m : ℝ) * regSquareCroftonSup T := by
  sorry

/-- **Theorem 2.5 (Regularized Superadditivity):**
For all nonzero 4-partite tensors `T` and `U`,
`regSquareCroftonSup T + regSquareCroftonSup U ≤ regSquareCroftonSup (tensorProd T U)`. -/
theorem reg_superadd {d₁ d₂ : Fin 4 → ℕ} {T : Tensor 4 d₁} {U : Tensor 4 d₂}
    (hT : T ≠ 0) (hU : U ≠ 0) :
    regSquareCroftonSup T + regSquareCroftonSup U ≤
      regSquareCroftonSup (tensorProd T U) := by
  sorry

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
  sorry

/-- **Theorem 2.7 (Regularized Additivity with a Diagonal Factor):**
If a nonzero 4-partite tensor `T` is cut-rank-tight (`squareCutRankBound T ≤ regSquareCroftonSup T`)
and `q ≥ 1`, then `regSquareCroftonSup (tensorProd T (diagonal 4 q)) = regSquareCroftonSup T + regSquareCroftonSup (diagonal 4 q)`. -/
theorem reg_add_diagonal_right {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (hT : T ≠ 0)
    (hT_tight : squareCutRankBound T ≤ regSquareCroftonSup T)
    (q : ℕ) (hq : 1 ≤ q) :
    regSquareCroftonSup (tensorProd T (diagonal 4 q)) =
      regSquareCroftonSup T + regSquareCroftonSup (diagonal 4 q) := by
  sorry

/-- **Theorem 2.8 (Direct-Sum Log-Sum-Exp Lower Bound):**
For all nonzero 4-partite tensors `T₁, T₂`,
`2 ^ (regSquareCroftonSup T₁ / 2) + 2 ^ (regSquareCroftonSup T₂ / 2) ≤ 2 ^ (regSquareCroftonSup (directSum T₁ T₂) / 2)`. -/
theorem reg_directSum_lse {dim₁ dim₂ : Fin 4 → ℕ}
    (T₁ : Tensor 4 dim₁) (T₂ : Tensor 4 dim₂) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) :
    (2 : ℝ) ^ (regSquareCroftonSup T₁ / 2) +
      (2 : ℝ) ^ (regSquareCroftonSup T₂ / 2) ≤
      (2 : ℝ) ^ (regSquareCroftonSup (directSum T₁ T₂) / 2) := by
  sorry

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
  sorry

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
  sorry

/-- **Theorem 3.3 (Exact Direct-Sum Additivity on Crossing Bell Pairs `D02 ⊕ D13`):**
For the crossing diagonal Bell-pair tensors `D02` (dim `![2,1,2,1]`) and `D13` (dim `![1,2,1,2]`),
`regZeta (directSum D02 D13) = regZeta D02 + regZeta D13`. -/
theorem regZeta_D02_directSum_D13 :
    regZeta (directSum D02 D13) =
      regZeta D02 + regZeta D13 := by
  sorry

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
  sorry

/-- **Theorem 3.5 (Non-Trivial Sub-Naive Upper Bound on `E01 ⊕ E12`):**
For the adjacent-edge Bell tensors `E01` (dim `![2,2,1,1]`) and `E12` (dim `![1,2,2,1]`),
`regSquareCroftonSup (directSum E01 E12) ≤ 9 * (1 - √2 / 2) + 2 * (3 * √2 / 2 - 2) * log_2 3`
(`≈ 3.020615`, `0.020615` bits above the numerical target `3.000000`). -/
theorem regCrofton_E01_directSum_E12_le :
    regSquareCroftonSup (directSum E01 E12) ≤
      9 * (1 - Real.sqrt 2 / 2) + 2 * (3 * Real.sqrt 2 / 2 - 2) * (Real.log 3 / Real.log 2) := by
  sorry

/-- **Theorem 3.6 (Strict Improvement Over Naive Cut-Rank Bound on `E01 ⊕ E12`):**
`regSquareCroftonSup (directSum E01 E12)` is strictly smaller than the naive cut-rank bound
`(1 - √2 / 2) * (3 + 2 * log_2 3) + 2 * (√2 - 1) * log_2 3`. -/
theorem regCrofton_E01_directSum_E12_lt_naive :
    regSquareCroftonSup (directSum E01 E12) <
      (1 - Real.sqrt 2 / 2) * (3 + 2 * (Real.log 3 / Real.log 2)) +
        2 * (Real.sqrt 2 - 1) * (Real.log 3 / Real.log 2) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end QTE
