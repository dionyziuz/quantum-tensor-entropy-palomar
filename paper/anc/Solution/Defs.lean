module

public import Mathlib

@[expose] public section

/-!
# Public Definitions: Quantum Tensor Entropy (QTE)

Author: Edwin Jongsma

Defines the standalone pure-Mathlib primitives of `namespace QTE`, matching `Challenge.lean`
character-for-character.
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

end QTE
