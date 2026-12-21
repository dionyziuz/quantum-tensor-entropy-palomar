module

public import Solution.Part3

@[expose] public section

/-! # Internal Proof Engine — Part 4 of 4 -/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace QTE

lemma c65_regPrice_D02q_ge (q : ℕ) (hq : 1 ≤ q) :
    Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) ≤
      qte_regSquareCroftonPrice (D02q q) := by
  have hother : ∀ s : Fin 4, s ≠ 0 → s ≠ 2 → dimD02q q s = 1 := by
    intro s h0 h2; fin_cases s <;> simp_all [dimD02q]
  have hother' : ∀ s : Fin 4, s ≠ 2 → s ≠ 0 → dimD02q q s = 1 :=
    fun s h2 h0 => hother s h0 h2
  have hdef : ∀ x : (s : Fin 4) → Fin (dimD02q q s),
      D02q q x = if (x 0).1 = (x 2).1 then 1 else 0 := fun _ => rfl
  have hdef' : ∀ x : (s : Fin 4) → Fin (dimD02q q s),
      D02q q x = if (x 2).1 = (x 0).1 then 1 else 0 := by
    intro x; simp only [D02q, eq_comm]
  have hS0 := c65_bell_cutEntropy 0 2 (by decide) q hq rfl rfl hother (D02q q) hdef {0}
    (by decide) (by decide)
  have hS2 := c65_bell_cutEntropy 2 0 (by decide) q hq rfl rfl hother' (D02q q) hdef' {2}
    (by decide) (by decide)
  have hS01 := c65_bell_cutEntropy 0 2 (by decide) q hq rfl rfl hother (D02q q) hdef {0, 1}
    (by decide) (by decide)
  have hS12 := c65_bell_cutEntropy 2 0 (by decide) q hq rfl rfl hother' (D02q q) hdef' {1, 2}
    (by decide) (by decide)
  have hS1 : 0 ≤ cutEntropy (D02q q) {1} := c24_cutEntropy_nonneg (D02q q) {1}
  have hS3 : 0 ≤ cutEntropy (D02q q) {3} := c24_cutEntropy_nonneg (D02q q) {3}
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 ≤ 2 := by
      have h2 := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h2
    linarith
  have hle1 : Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) ≤
      squareCroftonEntropy (D02q q) := by
    unfold squareCroftonEntropy; rw [hS0, hS2, hS01, hS12]; nlinarith
  have hnz := c60_D02_ne_zero q hq
  exact hle1.trans ((c24_squareCroftonEntropy_le_squareCroftonPrice _ hnz).trans
    (c24_squareCroftonPrice_le_qte_reg _ hnz))

lemma c65_regPrice_D13q_ge (q : ℕ) (hq : 1 ≤ q) :
    Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) ≤
      qte_regSquareCroftonPrice (D13q q) := by
  have hother : ∀ s : Fin 4, s ≠ 1 → s ≠ 3 → dimD13q q s = 1 := by
    intro s h1 h3; fin_cases s <;> simp_all [dimD13q]
  have hother' : ∀ s : Fin 4, s ≠ 3 → s ≠ 1 → dimD13q q s = 1 :=
    fun s h3 h1 => hother s h1 h3
  have hdef : ∀ x : (s : Fin 4) → Fin (dimD13q q s),
      D13q q x = if (x 1).1 = (x 3).1 then 1 else 0 := fun _ => rfl
  have hdef' : ∀ x : (s : Fin 4) → Fin (dimD13q q s),
      D13q q x = if (x 3).1 = (x 1).1 then 1 else 0 := by
    intro x; simp only [D13q, eq_comm]
  have hS1 := c65_bell_cutEntropy 1 3 (by decide) q hq rfl rfl hother (D13q q) hdef {1}
    (by decide) (by decide)
  have hS3 := c65_bell_cutEntropy 3 1 (by decide) q hq rfl rfl hother' (D13q q) hdef' {3}
    (by decide) (by decide)
  have hS01 := c65_bell_cutEntropy 1 3 (by decide) q hq rfl rfl hother (D13q q) hdef {0, 1}
    (by decide) (by decide)
  have hS12 := c65_bell_cutEntropy 1 3 (by decide) q hq rfl rfl hother (D13q q) hdef {1, 2}
    (by decide) (by decide)
  have hS0 : 0 ≤ cutEntropy (D13q q) {0} := c24_cutEntropy_nonneg (D13q q) {0}
  have hS2 : 0 ≤ cutEntropy (D13q q) {2} := c24_cutEntropy_nonneg (D13q q) {2}
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 ≤ 2 := by
      have h2 := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h2
    linarith
  have hle1 : Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) ≤
      squareCroftonEntropy (D13q q) := by
    unfold squareCroftonEntropy; rw [hS1, hS3, hS01, hS12]; nlinarith
  have hnz := c60_D13_ne_zero q hq
  exact hle1.trans ((c24_squareCroftonEntropy_le_squareCroftonPrice _ hnz).trans
    (c24_squareCroftonPrice_le_qte_reg _ hnz))

theorem c65_regZeta_D02q_directSum_D13q (q : ℕ) (hq : 1 ≤ q) :
    c55_regZeta (directSum (D02q q) (D13q q)) =
      c55_regZeta (D02q q) + c55_regZeta (D13q q) ∧
    qte_regSquareCroftonPrice (D02q q) =
      Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) ∧
    qte_regSquareCroftonPrice (D13q q) =
      Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) ∧
    qte_regSquareCroftonPrice (directSum (D02q q) (D13q q)) =
      2 + Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) :=
  c64_regZeta_D02q_directSum_D13q_of_lower q hq
    (c65_regPrice_D02q_ge q hq) (c65_regPrice_D13q_ge q hq)

lemma c65_log2_choose_mul_two_pow_le (n k : ℕ) (hk : k ≤ n) :
    Real.log ((Nat.choose n k * 2 ^ k : ℕ) : ℝ) / Real.log 2 ≤ (n : ℝ) + (k : ℝ) := by
  have h := c60_log2_choose_mul_pow_le n (n - k) 2 (Nat.sub_le n k) (by omega)
  rw [Nat.choose_symm hk, Nat.sub_sub_self hk] at h
  have hlog2 : Real.log ((2 : ℕ) : ℝ) / Real.log 2 = 1 := by
    rw [Nat.cast_ofNat, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  rw [hlog2, mul_one, Nat.cast_sub hk] at h
  linarith

lemma c66_api_probe_sq {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    squareCroftonEntropy T =
      (1 - Real.sqrt 2 / 2) * (cutEntropy T {0} + cutEntropy T {1} + cutEntropy T {2} + cutEntropy T {3}) +
      (Real.sqrt 2 - 1) * (cutEntropy T {0, 1} + cutEntropy T {1, 2}) := by
  unfold squareCroftonEntropy; ring

lemma c67_tensorNormSq_pos {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) :
    0 < tensorNormSq T := by
  rw [c59_tensorNormSq_eq_sum_normSq]
  have hex : ∃ x, T x ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (funext h)
  obtain ⟨x₀, hx₀⟩ := hex
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨x₀, Finset.mem_univ x₀, Complex.normSq_pos.mpr hx₀⟩

lemma c67_herm_diag_of_spectral {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix α α ℂ).conjTranspose * H *
      (hH.eigenvectorUnitary : Matrix α α ℂ) =
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
  let U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
  have hU1 : U.conjTranspose * U = 1 := hH.eigenvectorUnitary.2.1
  have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * U.conjTranspose :=
    hH.spectral_theorem
  calc U.conjTranspose * H * U
      = U.conjTranspose * (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * U.conjTranspose) * U := by
          rw [← hspec]
    _ = (U.conjTranspose * U) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (U.conjTranspose * U) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one]

def c67_singStep {n : ℕ} {α β : Type*} (f : α → Fin (n + 1)) (g : β → Bool)
    (p : α × β) : Fin (n + 2) :=
  if g p.2 then (f p.1).succ else (f p.1).castSucc

def c67_pairStep {n : ℕ} {α β : Type*} (f : α → Fin (n + 2)) (g : β → Fin 3)
    (p : α × β) : Fin (n + 3) :=
  if (f p.1).1 = 0 then 0
  else if g p.2 = 2 then (f p.1).succ
  else if g p.2 = 1 then (f p.1).castSucc
  else 0

abbrev c67_dE : Fin 4 → ℕ := fun s => dimE01 s + dimE12 s

noncomputable abbrev c67_E : Tensor 4 c67_dE := directSum E01 E12

lemma c67_E_ne_zero : c67_E ≠ 0 := by
  intro h
  apply c65_E01_ne_zero
  funext i
  have hi := congr_fun h (fun s => ⟨(i s).1, Nat.lt_of_lt_of_le (i s).2 (Nat.le_add_right _ _)⟩)
  have hlt : ∀ s : Fin 4, (i s).1 < dimE01 s := fun s => (i s).2
  dsimp only [c67_E, directSum] at hi
  rw [dif_pos hlt] at hi
  simpa using hi

lemma c67_E_supp (r : (s : Fin 4) → Fin (c67_dE s)) (hr : c67_E r ≠ 0) :
    ((r 0).1 < 2 ∧ (r 2).1 = 0 ∧ (r 3).1 = 0) ∨
    ((r 0).1 = 2 ∧ 1 ≤ (r 2).1 ∧ (r 3).1 = 1) := by
  dsimp only [c67_E, directSum] at hr
  have hd0 : dimE01 0 = 2 ∧ dimE12 0 = 1 := by decide
  have hd2 : dimE01 2 = 1 ∧ dimE12 2 = 2 := by decide
  have hd3 : dimE01 3 = 1 ∧ dimE12 3 = 1 := by decide
  split_ifs at hr with h₁ h₂
  · left
    have h0 := h₁ 0
    have h2 := h₁ 2
    have h3 := h₁ 3
    omega
  · right
    have h0 := h₂ 0
    have h2 := h₂ 2
    have h3 := h₂ 3
    have hb0 := (r 0).2
    have hb3 := (r 3).2
    dsimp only [c67_dE] at hb0 hb3
    omega
  · exact absurd rfl hr

def c67_g0 (r : Fin (c67_dE 0)) : Bool := decide (r.1 = 2)

def c67_g2 (r : Fin (c67_dE 2)) : Bool := decide (r.1 = 0)

def c67_g23 (p : Fin (c67_dE 2) × Fin (c67_dE 3)) : Fin 3 :=
  if p.1.1 = 0 ∧ p.2.1 = 0 then 2 else if 1 ≤ p.1.1 ∧ p.2.1 = 1 then 1 else 0

def c67_g03 (p : Fin (c67_dE 0) × Fin (c67_dE 3)) : Fin 3 :=
  if p.1.1 = 2 ∧ p.2.1 = 1 then 2 else if p.1.1 < 2 ∧ p.2.1 = 0 then 1 else 0

def c67_w0 : (n : ℕ) → Fin (powDim4 c67_dE n 0) → Fin (n + 1)
  | 0, _ => 0
  | n + 1, x => c67_singStep (c67_w0 n) c67_g0 (finProdFinEquiv.symm x)

def c67_w2 : (n : ℕ) → Fin (powDim4 c67_dE n 2) → Fin (n + 1)
  | 0, _ => 0
  | n + 1, x => c67_singStep (c67_w2 n) c67_g2 (finProdFinEquiv.symm x)

def c67_w23 : (n : ℕ) → Fin (powDim4 c67_dE n 2) × Fin (powDim4 c67_dE n 3) → Fin (n + 2)
  | 0, _ => ⟨1, by omega⟩
  | n + 1, (x₂, x₃) =>
      let p₂ := finProdFinEquiv.symm x₂
      let p₃ := finProdFinEquiv.symm x₃
      c67_pairStep (c67_w23 n) c67_g23 ((p₂.1, p₃.1), (p₂.2, p₃.2))

def c67_w03 : (n : ℕ) → Fin (powDim4 c67_dE n 0) × Fin (powDim4 c67_dE n 3) → Fin (n + 2)
  | 0, _ => ⟨1, by omega⟩
  | n + 1, (x₀, x₃) =>
      let p₀ := finProdFinEquiv.symm x₀
      let p₃ := finProdFinEquiv.symm x₃
      c67_pairStep (c67_w03 n) c67_g03 ((p₀.1, p₃.1), (p₀.2, p₃.2))

lemma c67_card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a : α => P (e a))).card = (Finset.univ.filter P).card := by
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha
  · intro a₁ _ a₂ _ h; exact e.injective h
  · intro b hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    simpa [e.apply_symm_apply] using hb

lemma c67_pow_E_supp : ∀ (n : ℕ) (idx : (s : Fin 4) → Fin (powDim4 c67_dE n s)),
    tensorPow4 c67_E n idx ≠ 0 →
      (1 ≤ (c67_w23 n (idx 2, idx 3)).1 ∧
        n ≤ (c67_w0 n (idx 0)).1 + ((c67_w23 n (idx 2, idx 3)).1 - 1)) ∧
      (1 ≤ (c67_w03 n (idx 0, idx 3)).1 ∧
        n ≤ (c67_w2 n (idx 2)).1 + ((c67_w03 n (idx 0, idx 3)).1 - 1))
  | 0, _, _ => by simp [c67_w0, c67_w23, c67_w2, c67_w03]
  | n + 1, idx, hne => by
      dsimp only [tensorPow4, tensorProd] at hne
      have hq : tensorPow4 c67_E n (fun s => (finProdFinEquiv.symm (idx s)).1) ≠ 0 :=
        left_ne_zero_of_mul hne
      have hr : c67_E (fun s => (finProdFinEquiv.symm (idx s)).2) ≠ 0 :=
        right_ne_zero_of_mul hne
      obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := c67_pow_E_supp n _ hq
      have hsupp := c67_E_supp _ hr
      dsimp only [c67_w0, c67_w23, c67_w2, c67_w03, c67_singStep, c67_pairStep]
      rcases hsupp with ⟨hr0, hr2, hr3⟩ | ⟨hr0, hr2, hr3⟩
      · have hg0 : c67_g0 (finProdFinEquiv.symm (idx 0)).2 = false := by
          simp [c67_g0]; omega
        have hg2 : c67_g2 (finProdFinEquiv.symm (idx 2)).2 = true := by
          simp [c67_g2, hr2]
        have hg23 : c67_g23 ((finProdFinEquiv.symm (idx 2)).2, (finProdFinEquiv.symm (idx 3)).2) = 2 := by
          simp [c67_g23, hr2, hr3]
        have hg03 : c67_g03 ((finProdFinEquiv.symm (idx 0)).2, (finProdFinEquiv.symm (idx 3)).2) = 1 := by
          simp only [c67_g03, hr3, hr0, Nat.zero_ne_one, and_false, ↓reduceIte, and_true]
        have h1ne : (c67_w23 n ((finProdFinEquiv.symm (idx 2)).1, (finProdFinEquiv.symm (idx 3)).1)).1 ≠ 0 := by omega
        have h2ne : (c67_w03 n ((finProdFinEquiv.symm (idx 0)).1, (finProdFinEquiv.symm (idx 3)).1)).1 ≠ 0 := by omega
        simp only [hg0, Bool.false_eq_true, ↓reduceIte, hg2, h1ne, h2ne, hg23, hg03,
          show (1 : Fin 3) ≠ 2 by decide, Fin.val_castSucc, Fin.val_succ]
        omega
      · have hg0 : c67_g0 (finProdFinEquiv.symm (idx 0)).2 = true := by
          simp [c67_g0, hr0]
        have hg2 : c67_g2 (finProdFinEquiv.symm (idx 2)).2 = false := by
          simp [c67_g2]; omega
        have hg23 : c67_g23 ((finProdFinEquiv.symm (idx 2)).2, (finProdFinEquiv.symm (idx 3)).2) = 1 := by
          have hr2ne : (finProdFinEquiv.symm (idx 2)).2.1 ≠ 0 := by omega
          simp [c67_g23, hr2ne, hr2, hr3]
        have hg03 : c67_g03 ((finProdFinEquiv.symm (idx 0)).2, (finProdFinEquiv.symm (idx 3)).2) = 2 := by
          simp [c67_g03, hr0, hr3]
        have h1ne : (c67_w23 n ((finProdFinEquiv.symm (idx 2)).1, (finProdFinEquiv.symm (idx 3)).1)).1 ≠ 0 := by omega
        have h2ne : (c67_w03 n ((finProdFinEquiv.symm (idx 0)).1, (finProdFinEquiv.symm (idx 3)).1)).1 ≠ 0 := by omega
        simp only [hg0, Bool.false_eq_true, ↓reduceIte, hg2, h1ne, h2ne, hg23, hg03,
          show (1 : Fin 3) ≠ 2 by decide, Fin.val_castSucc, Fin.val_succ]
        omega

def c67_mkIdx {d : Fin 4 → ℕ} (i0 : Fin (d 0)) (i1 : Fin (d 1)) (i2 : Fin (d 2)) (i3 : Fin (d 3)) :
    (s : Fin 4) → Fin (d s)
  | ⟨0, _⟩ => i0
  | ⟨1, _⟩ => i1
  | ⟨2, _⟩ => i2
  | ⟨3, _⟩ => i3

def c67_idxEquiv (d : Fin 4 → ℕ) :
    (Fin (d 0) × Fin (d 1) × Fin (d 2) × Fin (d 3)) ≃ ((s : Fin 4) → Fin (d s)) where
  toFun p := c67_mkIdx p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv x := by funext s; fin_cases s <;> rfl

lemma c67_powDim_eq_pow (d : Fin 4 → ℕ) (s : Fin 4) :
    ∀ n : ℕ, powDim4 d n s = (d s) ^ n
  | 0 => rfl
  | n + 1 => by
      change powDim4 d n s * d s = (d s) ^ (n + 1)
      rw [c67_powDim_eq_pow d s n, pow_succ]

lemma c67_card_sing_eq {d : Fin 4 → ℕ} (s₀ : Fin 4) :
    Fintype.card ((s : ({s₀} : Finset (Fin 4))) → Fin (d s.1)) = d s₀ := by
  let e : ((s : ({s₀} : Finset (Fin 4))) → Fin (d s.1)) ≃ Fin (d s₀) :=
    { toFun := fun f => f ⟨s₀, Finset.mem_singleton_self s₀⟩
      invFun := fun a s => Fin.cast (by rw [Finset.mem_singleton.mp s.2]) a
      left_inv := fun f => by
        funext ⟨s, hs⟩
        have h := Finset.mem_singleton.mp hs
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

lemma c68_diag_ker_finrank {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.diagonal d).mulVecLin) =
      (Finset.univ.filter (fun i => d i = 0)).card := by
  let e : LinearMap.ker (Matrix.diagonal d).mulVecLin ≃ₗ[ℂ] ({i : α // d i = 0} → ℂ) :=
    { toFun := fun v i => v.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨fun i => if h : d i = 0 then w ⟨i, h⟩ else 0, by
        rw [LinearMap.mem_ker]
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.zero_apply]
        by_cases h : d i = 0
        · simp only [h, zero_mul]
        · simp only [h, ↓reduceDIte, mul_zero]⟩
      left_inv := fun v => by
        ext i
        have hv : d i * v.1 i = 0 := by
          have := congr_fun v.2 i
          simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.mul_apply,
            Pi.zero_apply] using this
        by_cases h : d i = 0
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          exact ((mul_eq_zero.mp hv).resolve_left h).symm
      right_inv := fun w => by
        ext ⟨i, hi⟩
        simp only [hi, ↓reduceDIte] }
  rw [e.finrank_eq, Module.finrank_pi ℂ, Fintype.card_subtype]

lemma c68_unitary_diag_ker_finrank {α : Type*} [Fintype α] [DecidableEq α]
    (H W : Matrix α α ℂ) (d : α → ℂ) (μ : ℂ)
    (hW1 : W * W.conjTranspose = 1) (hW2 : W.conjTranspose * W = 1)
    (hH : H = W * Matrix.diagonal d * W.conjTranspose) :
    Module.finrank ℂ (LinearMap.ker (H - μ • 1).mulVecLin) =
      (Finset.univ.filter (fun i => d i = μ)).card := by
  have h1 : μ • (1 : Matrix α α ℂ) = W * Matrix.diagonal (fun _ => μ) * W.conjTranspose := by
    have hdiag : Matrix.diagonal (fun _ : α => μ) = μ • (1 : Matrix α α ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW1]
  have hsub : H - μ • 1 = W * Matrix.diagonal (fun i => d i - μ) * W.conjTranspose := by
    rw [hH, h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  let e : LinearMap.ker (H - μ • 1).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (Matrix.diagonal (fun i => d i - μ)).mulVecLin :=
    { toFun := fun v => ⟨W.conjTranspose.mulVec v.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hv : ((W * Matrix.diagonal (fun i => d i - μ)) * W.conjTranspose).mulVec v.1 = 0 := by
          rw [← hsub]; exact v.2
        have h2 := congr_arg W.conjTranspose.mulVec hv
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW2, Matrix.one_mul,
          ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h2
        exact h2⟩
      map_add' := fun _ _ => by ext; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ => by ext; simp [Matrix.mulVec_smul]
      invFun := fun w => ⟨W.mulVec w.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hsub, Matrix.mulVec_mulVec,
          Matrix.mul_assoc (W * Matrix.diagonal (fun i => d i - μ)), hW2, Matrix.mul_one,
          ← Matrix.mulVec_mulVec]
        have hw : (Matrix.diagonal (fun i => d i - μ)).mulVec w.1 = 0 := w.2
        rw [hw, Matrix.mulVec_zero]⟩
      left_inv := fun v => by
        ext; simp [Matrix.mulVec_mulVec, hW1]
      right_inv := fun w => by
        ext; simp [Matrix.mulVec_mulVec, hW2] }
  rw [e.finrank_eq, c68_diag_ker_finrank]
  congr 1; ext i; simp [sub_eq_zero]

lemma c68_herm_spectral_eq {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    let U : Matrix α α ℂ := hH.eigenvectorUnitary
    U * U.conjTranspose = 1 ∧ U.conjTranspose * U = 1 ∧
      H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * U.conjTranspose := by
  let U : Matrix α α ℂ := hH.eigenvectorUnitary
  have hU1 : U * U.conjTranspose = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : U.conjTranspose * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  refine ⟨hU1, hU2, ?_⟩
  have hd := c67_herm_diag_of_spectral hH
  calc H = (U * U.conjTranspose) * H * (U * U.conjTranspose) := by
        rw [hU1, Matrix.one_mul, Matrix.mul_one]
    _ = U * (U.conjTranspose * H * U) * U.conjTranspose := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * U.conjTranspose := by rw [hd]

lemma c68_herm_transpose_ker_finrank {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    Module.finrank ℂ (LinearMap.ker (H.transpose - (μ : ℂ) • 1).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (H - (μ : ℂ) • 1).mulVecLin) := by
  obtain ⟨hU1, hU2, hspec⟩ := c68_herm_spectral_eq hH
  let U : Matrix α α ℂ := hH.eigenvectorUnitary
  let W : Matrix α α ℂ := U.map star
  have hW1 : W * W.conjTranspose = 1 := by
    ext i j
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
    have hij := congr_arg star (congr_fun (congr_fun hU1 i) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
      Matrix.one_apply] at hij
    simpa only [mul_comm, Matrix.one_apply, apply_ite star, star_one, star_zero] using hij
  have hW2 : W.conjTranspose * W = 1 := by
    ext i j
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
    have hij := congr_arg star (congr_fun (congr_fun hU2 i) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
      Matrix.one_apply] at hij
    simpa only [mul_comm, Matrix.one_apply, apply_ite star, star_one, star_zero] using hij
  have hHt : H.transpose = W * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * W.conjTranspose := by
    ext i j
    have hji := congr_fun (congr_fun hspec j) i
    simp only [Matrix.transpose_apply, hji]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, W, Matrix.map_apply, star_star]
    ring
  rw [c68_unitary_diag_ker_finrank H.transpose W _ (μ : ℂ) hW1 hW2 hHt,
      c68_unitary_diag_ker_finrank H U _ (μ : ℂ) hU1 hU2 hspec]

def c68_e0 (d : Fin 4 → ℕ) : ((s : ({0} : Finset (Fin 4))) → Fin (d s.1)) ≃ Fin (d 0) where
  toFun x := x ⟨0, by decide⟩
  invFun a := fun ⟨s, hs⟩ => match s, hs with
    | ⟨0, _⟩, _ => a
    | ⟨1, _⟩, h => absurd h (by simp [Fin.ext_iff])
    | ⟨2, _⟩, h => absurd h (by simp [Fin.ext_iff])
    | ⟨3, _⟩, h => absurd h (by simp [Fin.ext_iff])
  left_inv x := by funext ⟨s, hs⟩; fin_cases s <;> first | rfl | exact absurd hs (by decide)
  right_inv _ := rfl

def c68_e0c (d : Fin 4 → ℕ) :
    ((s : {s : Fin 4 // s ∉ ({0} : Finset (Fin 4))}) → Fin (d s.1)) ≃
      (Fin (d 2) × Fin (d 3)) × Fin (d 1) where
  toFun x := ((x ⟨2, by decide⟩, x ⟨3, by decide⟩), x ⟨1, by decide⟩)
  invFun p := fun ⟨s, hs⟩ => match s, hs with
    | ⟨0, _⟩, h => absurd h (by simp [Fin.ext_iff])
    | ⟨1, _⟩, _ => p.2
    | ⟨2, _⟩, _ => p.1.1
    | ⟨3, _⟩, _ => p.1.2
  left_inv x := by funext ⟨s, hs⟩; fin_cases s <;> first | rfl | exact absurd hs (by decide)
  right_inv _ := rfl

def c68_e2 (d : Fin 4 → ℕ) : ((s : ({2} : Finset (Fin 4))) → Fin (d s.1)) ≃ Fin (d 2) where
  toFun x := x ⟨2, by decide⟩
  invFun a := fun ⟨s, hs⟩ => match s, hs with
    | ⟨0, _⟩, h => absurd h (by simp [Fin.ext_iff])
    | ⟨1, _⟩, h => absurd h (by simp [Fin.ext_iff])
    | ⟨2, _⟩, _ => a
    | ⟨3, _⟩, h => absurd h (by simp [Fin.ext_iff])
  left_inv x := by funext ⟨s, hs⟩; fin_cases s <;> first | rfl | exact absurd hs (by decide)
  right_inv _ := rfl

def c68_e2c (d : Fin 4 → ℕ) :
    ((s : {s : Fin 4 // s ∉ ({2} : Finset (Fin 4))}) → Fin (d s.1)) ≃
      (Fin (d 0) × Fin (d 3)) × Fin (d 1) where
  toFun x := ((x ⟨0, by decide⟩, x ⟨3, by decide⟩), x ⟨1, by decide⟩)
  invFun p := fun ⟨s, hs⟩ => match s, hs with
    | ⟨0, _⟩, _ => p.1.1
    | ⟨1, _⟩, _ => p.2
    | ⟨2, _⟩, h => absurd h (by simp [Fin.ext_iff])
    | ⟨3, _⟩, _ => p.1.2
  left_inv x := by funext ⟨s, hs⟩; fin_cases s <;> first | rfl | exact absurd hs (by decide)
  right_inv _ := rfl

lemma c68_localFilterAct_mkIdx {d : Fin 4 → ℕ}
    (A : (s : Fin 4) → Matrix (Fin (d s)) (Fin (d s)) ℂ) (E : Tensor 4 d)
    (i0 : Fin (d 0)) (i1 : Fin (d 1)) (i2 : Fin (d 2)) (i3 : Fin (d 3)) :
    localFilterAct A E (c67_mkIdx i0 i1 i2 i3) =
      ∑ x0 : Fin (d 0), ∑ x1 : Fin (d 1), ∑ x2 : Fin (d 2), ∑ x3 : Fin (d 3),
        A 0 i0 x0 * A 1 i1 x1 * A 2 i2 x2 * A 3 i3 x3 * E (c67_mkIdx x0 x1 x2 x3) := by
  unfold localFilterAct
  rw [← (c67_idxEquiv d).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_four]
  rfl

lemma c69_gram_ker_finrank {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℂ) {μ : ℂ} (hμ : μ ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (M * M.conjTranspose - μ • (1 : Matrix α α ℂ)).mulVecLin) =
    Module.finrank ℂ (LinearMap.ker (M.conjTranspose * M - μ • (1 : Matrix β β ℂ)).mulVecLin) := by
  have hv : ∀ v : α → ℂ,
      v ∈ LinearMap.ker (M * M.conjTranspose - μ • (1 : Matrix α α ℂ)).mulVecLin →
      M.mulVec (M.conjTranspose.mulVec v) = μ • v := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv
  have hw : ∀ w : β → ℂ,
      w ∈ LinearMap.ker (M.conjTranspose * M - μ • (1 : Matrix β β ℂ)).mulVecLin →
      M.conjTranspose.mulVec (M.mulVec w) = μ • w := by
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
    exact hw
  let f : LinearMap.ker (M * M.conjTranspose - μ • (1 : Matrix α α ℂ)).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (M.conjTranspose * M - μ • (1 : Matrix β β ℂ)).mulVecLin :=
    { toFun := fun v => ⟨M.conjTranspose.mulVec v.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          ← Matrix.mulVec_mulVec, hv v.1 v.2, Matrix.mulVec_smul,
          Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul _ _ _)
      invFun := fun w => ⟨μ⁻¹ • M.mulVec w.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hw w.1 w.2,
          Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
          smul_comm, sub_self]⟩
      left_inv := fun v => Subtype.ext (by
        change μ⁻¹ • M.mulVec (M.conjTranspose.mulVec v.1) = v.1
        rw [hv v.1 v.2, inv_smul_smul₀ hμ])
      right_inv := fun w => Subtype.ext (by
        change M.conjTranspose.mulVec (μ⁻¹ • M.mulVec w.1) = w.1
        rw [Matrix.mulVec_smul, hw w.1 w.2, inv_smul_smul₀ hμ]) }
  exact LinearEquiv.finrank_eq f

lemma c69_cutEntropy_compl_eq {d : Fin 4 → ℕ} (F : Tensor 4 d) (L : Finset (Fin 4)) :
    cutEntropy F Lᶜ = cutEntropy F L := by
  let e₁ : ((s : (Lᶜ : Finset (Fin 4))) → Fin (d s.1)) ≃ ((s : {s : Fin 4 // s ∉ L}) → Fin (d s.1)) :=
    { toFun := fun f s => f ⟨s.1, Finset.mem_compl.mpr s.2⟩
      invFun := fun g s => g ⟨s.1, Finset.mem_compl.mp s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : ((s : {s : Fin 4 // s ∉ (Lᶜ : Finset (Fin 4))}) → Fin (d s.1)) ≃ ((s : L) → Fin (d s.1)) :=
    { toFun := fun f s => f ⟨s.1, Finset.mem_compl.not.mpr (not_not.mpr s.2)⟩
      invFun := fun g s => g ⟨s.1, not_not.mp (Finset.mem_compl.not.mp s.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let M : Matrix ((s : L) → Fin (d s.1)) ((s : {s : Fin 4 // s ∉ L}) → Fin (d s.1)) ℂ :=
    Matrix.of (fun a c => normalizeTensor F (combineIdx L a c))
  have hML : reducedDensityMatrix F L = M * M.conjTranspose := by
    ext a b
    simp only [reducedDensityMatrix, M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hcomb : ∀ a' c', combineIdx Lᶜ a' c' = combineIdx L (e₂ c') (e₁ a') := by
    intro a' c'
    funext s
    dsimp only [combineIdx]
    by_cases hs : s ∈ L
    · have hsc : s ∉ (Lᶜ : Finset (Fin 4)) := Finset.mem_compl.not.mpr (not_not.mpr hs)
      simp only [hs, hsc, ↓reduceDIte]
      rfl
    · have hsc : s ∈ (Lᶜ : Finset (Fin 4)) := Finset.mem_compl.mpr hs
      simp only [hs, hsc, ↓reduceDIte]
      rfl
  have hMLc : Matrix.reindex e₁ e₁ (reducedDensityMatrix F Lᶜ) = (M.conjTranspose * M).transpose := by
    ext c₁ c₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, reducedDensityMatrix,
      Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply]
    rw [← e₂.sum_comp]
    refine Finset.sum_congr rfl (fun c' _ => ?_)
    rw [hcomb (e₁.symm c₁) c', hcomb (e₁.symm c₂) c', e₁.apply_symm_apply, e₁.apply_symm_apply, mul_comm]
  have hre : ∀ (μ : ℂ),
      Module.finrank ℂ (LinearMap.ker (reducedDensityMatrix F Lᶜ - μ • 1).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (Matrix.reindex e₁ e₁ (reducedDensityMatrix F Lᶜ) - μ • 1).mulVecLin) := by
    intro μ
    have hact : ∀ (v : ((s : (Lᶜ : Finset (Fin 4))) → Fin (d s.1)) → ℂ)
        (i : (s : {s : Fin 4 // s ∉ L}) → Fin (d s.1)),
        (Matrix.reindex e₁ e₁ (reducedDensityMatrix F Lᶜ) - μ • 1).mulVec (v ∘ e₁.symm) i =
        (reducedDensityMatrix F Lᶜ - μ • 1).mulVec v (e₁.symm i) := by
      intro v i
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      exact e₁.symm.sum_comp (fun j => reducedDensityMatrix F Lᶜ (e₁.symm i) j * v j)
    let g : LinearMap.ker (reducedDensityMatrix F Lᶜ - μ • 1).mulVecLin ≃ₗ[ℂ]
        LinearMap.ker (Matrix.reindex e₁ e₁ (reducedDensityMatrix F Lᶜ) - μ • 1).mulVecLin :=
      { toFun := fun v => ⟨v.1 ∘ e₁.symm, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          funext i
          rw [hact v.1 i]
          have hv := v.2
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
          exact congr_fun hv (e₁.symm i)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨w.1 ∘ e₁, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          funext j
          have hw := w.2
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
          have h1 := congr_fun hw (e₁ j)
          have h2 : (w.1 ∘ e₁) ∘ e₁.symm = w.1 := by
            funext x; simp only [Function.comp_apply, Equiv.apply_symm_apply]
          rw [← h2, hact (w.1 ∘ e₁) (e₁ j), e₁.symm_apply_apply] at h1
          exact h1⟩
        left_inv := fun v => Subtype.ext (by
          funext j; simp only [Function.comp_apply, Equiv.symm_apply_apply])
        right_inv := fun w => Subtype.ext (by
          funext i; simp only [Function.comp_apply, Equiv.apply_symm_apply]) }
    exact LinearEquiv.finrank_eq g
  have hMH : (M.conjTranspose * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hHL : (reducedDensityMatrix F L).IsHermitian := by
    rw [hML, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hHc : (reducedDensityMatrix F Lᶜ).IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, reducedDensityMatrix, star_sum, star_mul, star_star]
  obtain ⟨hU1, hU2, hUL⟩ := c68_herm_spectral_eq hHL
  obtain ⟨hV1, hV2, hVc⟩ := c68_herm_spectral_eq hHc
  have hcard : ∀ μ : ℝ, μ ≠ 0 →
      (Finset.univ.filter (fun i => hHc.eigenvalues i = μ)).card =
      (Finset.univ.filter (fun i => hHL.eigenvalues i = μ)).card := by
    intro μ hμ
    have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
    have hc1 := c68_unitary_diag_ker_finrank (reducedDensityMatrix F Lᶜ) _ _ (μ : ℂ) hV1 hV2 hVc
    have hc2 := c68_unitary_diag_ker_finrank (reducedDensityMatrix F L) _ _ (μ : ℂ) hU1 hU2 hUL
    have hfilt1 : (Finset.univ.filter (fun i => (hHc.eigenvalues i : ℂ) = (μ : ℂ))).card =
        (Finset.univ.filter (fun i => hHc.eigenvalues i = μ)).card := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Complex.ofReal_inj]
    have hfilt2 : (Finset.univ.filter (fun i => (hHL.eigenvalues i : ℂ) = (μ : ℂ))).card =
        (Finset.univ.filter (fun i => hHL.eigenvalues i = μ)).card := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Complex.ofReal_inj]
    rw [← hfilt1, ← hfilt2, ← hc1, ← hc2, hre (μ : ℂ), hMLc,
      c68_herm_transpose_ker_finrank hMH μ, ← c69_gram_ker_finrank M hμC, ← hML]
  dsimp only [cutEntropy]
  congr 1
  let φ : ℝ → ℝ := fun x => x * Real.log x / Real.log 2
  have hφ0 : φ 0 = 0 := by simp [φ]
  let S : Finset ℝ := (Finset.univ.image hHc.eigenvalues ∪ Finset.univ.image hHL.eigenvalues).erase 0
  have hsum : ∀ {γ : Type} [Fintype γ] (f : γ → ℝ),
      (∀ i, f i ≠ 0 → f i ∈ S) →
      ∑ i : γ, φ (f i) = ∑ μ ∈ S, ((Finset.univ.filter (fun i => f i = μ)).card : ℝ) * φ μ := by
    intro γ _ f hf
    rw [← Finset.sum_filter_of_ne (p := fun i => f i ≠ 0) (fun i _ hne h0 => hne (by rw [h0, hφ0]))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun i hi => hf i (Finset.mem_filter.mp hi).2)]
    refine Finset.sum_congr rfl (fun μ hμ => ?_)
    have hμ0 : μ ≠ 0 := (Finset.mem_erase.mp hμ).1
    have hfeq : (Finset.univ.filter (fun i => f i ≠ 0)).filter (fun i => f i = μ) =
        Finset.univ.filter (fun i => f i = μ) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hμ0, h⟩⟩
    rw [hfeq]
    have hconst : ∑ i ∈ Finset.univ.filter (fun i => f i = μ), φ (f i) =
        ∑ _i ∈ Finset.univ.filter (fun i => f i = μ), φ μ :=
      Finset.sum_congr rfl (fun i hi => congrArg φ (Finset.mem_filter.mp hi).2)
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  change ∑ i, φ (hHc.eigenvalues i) = ∑ i, φ (hHL.eigenvalues i)
  rw [hsum hHc.eigenvalues (fun i hi => Finset.mem_erase.mpr ⟨hi, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩),
      hsum hHL.eigenvalues (fun i hi => Finset.mem_erase.mpr ⟨hi, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)]
  refine Finset.sum_congr rfl (fun μ hμ => ?_)
  rw [hcard μ (Finset.mem_erase.mp hμ).1]

lemma c69_tensorPow_ne_zero (n : ℕ) : tensorPow4 c67_E n ≠ 0 := by
  induction n with
  | zero =>
    intro h
    have h0 : tensorPow4 c67_E 0 (fun _ => ⟨0, Nat.zero_lt_one⟩) = 0 := congr_fun h _
    simp only [tensorPow4, diagonal] at h0
    exact one_ne_zero h0
  | succ n ih =>
    intro h
    have h1 : ∃ i, tensorPow4 c67_E n i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ih (funext hall)
    have h2 : ∃ j, c67_E j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact c67_E_ne_zero (funext hall)
    rcases h1 with ⟨i, hi⟩
    rcases h2 with ⟨j, hj⟩
    have h0 := congr_fun h (fun s => finProdFinEquiv (i s, j s))
    dsimp only [tensorPow4, tensorProd] at h0
    simp only [Equiv.symm_apply_apply] at h0
    exact mul_ne_zero hi hj h0

lemma c69_shannon_le_of_blk_card_choose_mul_two_pow {α : Type} [Fintype α] [DecidableEq α]
    (n : ℕ) (p : α → ℝ) (blk : α → Fin (n + 1))
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1)
    (hcard : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun a => blk a = k)).card ≤ Nat.choose n k.1 * 2 ^ k.1) :
    (- ∑ a : α, p a * Real.log (p a) / Real.log 2) ≤
      Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 + (n : ℝ) +
        ∑ a : α, p a * ((blk a).1 : ℝ) := by
  let w : Fin (n + 1) → ℝ := fun k => ((Nat.choose n k.1 * 2 ^ k.1 : ℕ) : ℝ)
  have hw_pos : ∀ k : Fin (n + 1), 0 < w k := by
    intro k
    have h1 : 0 < Nat.choose n k.1 := Nat.choose_pos (Nat.le_of_lt_succ k.2)
    have h2 : 0 < 2 ^ k.1 := by positivity
    exact Nat.cast_pos.mpr (Nat.mul_pos h1 h2)
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  let r : α → ℝ := fun a => (N * w (blk a))⁻¹
  have hr_pos : ∀ a : α, 0 < r a := fun a => inv_pos.mpr (mul_pos hN_pos (hw_pos (blk a)))
  have hsum_r : ∑ a : α, r a ≤ 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := blk)
      (fun a _ => (Finset.mem_univ (blk a) : blk a ∈ (Finset.univ : Finset (Fin (n + 1)))))]
    have hfiber : ∀ k : Fin (n + 1),
        ∑ a ∈ Finset.univ.filter (fun a => blk a = k), r a ≤ N⁻¹ := by
      intro k
      have hconst : ∑ a ∈ Finset.univ.filter (fun a => blk a = k), r a =
          ∑ _a ∈ Finset.univ.filter (fun a => blk a = k), (N * w k)⁻¹ :=
        Finset.sum_congr rfl (fun a ha => by
          dsimp only [r]
          rw [(Finset.mem_filter.mp ha).2])
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.univ.filter (fun a => blk a = k)).card : ℝ) ≤ w k :=
        Nat.cast_le.mpr (hcard k)
      have hwk : w k * (N * w k)⁻¹ = N⁻¹ := by
        apply mul_left_cancel₀ (mul_ne_zero hN_pos.ne' (hw_pos k).ne')
        calc (N * w k) * (w k * (N * w k)⁻¹)
            = w k * ((N * w k) * (N * w k)⁻¹) := by ring
          _ = w k * 1 := by rw [mul_inv_cancel₀ (mul_ne_zero hN_pos.ne' (hw_pos k).ne')]
          _ = w k := mul_one _
          _ = w k * 1 := (mul_one _).symm
          _ = w k * (N * N⁻¹) := by rw [mul_inv_cancel₀ hN_pos.ne']
          _ = (N * w k) * N⁻¹ := by ring
      calc ((Finset.univ.filter (fun a => blk a = k)).card : ℝ) * (N * w k)⁻¹
          ≤ w k * (N * w k)⁻¹ :=
            mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (mul_pos hN_pos (hw_pos k)).le)
        _ = N⁻¹ := hwk
    have hsum_N : ∑ _k : Fin (n + 1), N⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hN_pos.ne'
    calc ∑ k : Fin (n + 1), ∑ a ∈ Finset.univ.filter (fun a => blk a = k), r a
        ≤ ∑ _k : Fin (n + 1), N⁻¹ := Finset.sum_le_sum (fun k _ => hfiber k)
      _ = 1 := hsum_N
  have hgibbs : ∀ a : α, -(p a * Real.log (p a)) ≤ -(p a * Real.log (r a)) + (r a - p a) := by
    intro a
    rcases eq_or_lt_of_le (hp0 a) with h0 | hpos
    · rw [← h0]
      simp only [zero_mul, neg_zero, sub_zero, zero_add]
      exact (hr_pos a).le
    · have hle : Real.log (r a / p a) ≤ r a / p a - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hr_pos a) hpos)
      have hmul : Real.log (r a / p a) * p a ≤ (r a / p a - 1) * p a :=
        mul_le_mul_of_nonneg_right hle hpos.le
      rw [Real.log_div (hr_pos a).ne' hpos.ne', sub_mul, sub_mul,
        div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul,
        mul_comm (Real.log (r a)) (p a), mul_comm (Real.log (p a)) (p a)] at hmul
      linarith
  have hlog_r : ∀ a : α, -(p a * Real.log (r a)) = p a * (Real.log N + Real.log (w (blk a))) := by
    intro a
    dsimp only [r]
    rw [Real.log_inv, Real.log_mul hN_pos.ne' (hw_pos (blk a)).ne']
    ring
  have hmain : - ∑ a : α, p a * Real.log (p a) ≤
      ∑ a : α, p a * (Real.log N + Real.log (w (blk a))) := by
    have h1 : ∑ a : α, -(p a * Real.log (p a)) ≤
        ∑ a : α, (-(p a * Real.log (r a)) + (r a - p a)) :=
      Finset.sum_le_sum (fun a _ => hgibbs a)
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1] at h1
    have h2 : ∑ a : α, -(p a * Real.log (r a)) =
        ∑ a : α, p a * (Real.log N + Real.log (w (blk a))) :=
      Finset.sum_congr rfl (fun a _ => hlog_r a)
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlhs : (- ∑ a : α, p a * Real.log (p a)) / Real.log 2 =
      - ∑ a : α, p a * Real.log (p a) / Real.log 2 := by
    rw [neg_div, Finset.sum_div]
  have hdiv : (- ∑ a : α, p a * Real.log (p a) / Real.log 2) ≤
      ∑ a : α, p a * (Real.log N / Real.log 2 + Real.log (w (blk a)) / Real.log 2) := by
    rw [← hlhs]
    calc (- ∑ a : α, p a * Real.log (p a)) / Real.log 2
        ≤ (∑ a : α, p a * (Real.log N + Real.log (w (blk a)))) / Real.log 2 :=
          div_le_div_of_nonneg_right hmain hlog2.le
      _ = ∑ a : α, p a * (Real.log N + Real.log (w (blk a))) / Real.log 2 := by
          rw [Finset.sum_div]
      _ = ∑ a : α, p a * (Real.log N / Real.log 2 + Real.log (w (blk a)) / Real.log 2) :=
          Finset.sum_congr rfl (fun a _ => by ring)
  calc (- ∑ a : α, p a * Real.log (p a) / Real.log 2)
      ≤ ∑ a : α, p a * (Real.log N / Real.log 2 + Real.log (w (blk a)) / Real.log 2) := hdiv
    _ ≤ ∑ a : α, p a * (Real.log N / Real.log 2 + ((n : ℝ) + ((blk a).1 : ℝ))) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (hp0 a)
        have hlogw := c65_log2_choose_mul_two_pow_le n (blk a).1 (Nat.le_of_lt_succ (blk a).2)
        linarith
    _ = ∑ a : α, (p a * (Real.log N / Real.log 2 + (n : ℝ)) + p a * ((blk a).1 : ℝ)) :=
        Finset.sum_congr rfl (fun a _ => by ring)
    _ = (∑ a : α, p a) * (Real.log N / Real.log 2 + (n : ℝ)) + ∑ a : α, p a * ((blk a).1 : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = Real.log N / Real.log 2 + (n : ℝ) + ∑ a : α, p a * ((blk a).1 : ℝ) := by
        rw [hp1, one_mul]

lemma c69_shannon_le_of_blk_card_choose_mul_two_pow_sub {α : Type} [Fintype α] [DecidableEq α]
    (n : ℕ) (p : α → ℝ) (blk : α → Fin (n + 1))
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1)
    (hcard : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun a => blk a = k)).card ≤ Nat.choose n k.1 * 2 ^ (n - k.1)) :
    (- ∑ a : α, p a * Real.log (p a) / Real.log 2) ≤
      Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 + 2 * (n : ℝ) -
        ∑ a : α, p a * ((blk a).1 : ℝ) := by
  let blk' : α → Fin (n + 1) := fun a =>
    ⟨n - (blk a).1, Nat.lt_succ_of_le (Nat.sub_le n (blk a).1)⟩
  have hcard' : ∀ j : Fin (n + 1),
      (Finset.univ.filter (fun a => blk' a = j)).card ≤ Nat.choose n j.1 * 2 ^ j.1 := by
    intro j
    let k : Fin (n + 1) := ⟨n - j.1, Nat.lt_succ_of_le (Nat.sub_le n j.1)⟩
    have hfilt : Finset.univ.filter (fun a => blk' a = j) =
        Finset.univ.filter (fun a => blk a = k) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      have ha : (blk a).1 ≤ n := Nat.le_of_lt_succ (blk a).2
      have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
      change n - (blk a).1 = j.1 ↔ (blk a).1 = n - j.1
      omega
    rw [hfilt]
    have hk := hcard k
    have hsymm : Nat.choose n k.1 = Nat.choose n j.1 :=
      Nat.choose_symm (Nat.le_of_lt_succ j.2)
    have hsub : n - k.1 = j.1 := by
      have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
      change n - (n - j.1) = j.1
      omega
    rw [hsymm, hsub] at hk
    exact hk
  have h1 := c69_shannon_le_of_blk_card_choose_mul_two_pow n p blk' hp0 hp1 hcard'
  have hsum_blk' : ∑ a : α, p a * ((blk' a).1 : ℝ) =
      (n : ℝ) - ∑ a : α, p a * ((blk a).1 : ℝ) := by
    have hterm : ∀ a : α, p a * ((blk' a).1 : ℝ) = p a * (n : ℝ) - p a * ((blk a).1 : ℝ) := by
      intro a
      change p a * ((n - (blk a).1 : ℕ) : ℝ) = p a * (n : ℝ) - p a * ((blk a).1 : ℝ)
      rw [Nat.cast_sub (Nat.le_of_lt_succ (blk a).2), mul_sub]
    calc ∑ a : α, p a * ((blk' a).1 : ℝ)
        = ∑ a : α, (p a * (n : ℝ) - p a * ((blk a).1 : ℝ)) :=
          Finset.sum_congr rfl (fun a _ => hterm a)
      _ = (∑ a : α, p a) * (n : ℝ) - ∑ a : α, p a * ((blk a).1 : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = (n : ℝ) - ∑ a : α, p a * ((blk a).1 : ℝ) := by
          rw [hp1, one_mul]
  linarith

lemma c69_doubly_stochastic_shannon_le {α β : Type} [Fintype α] [Fintype β]
    (lam : α → ℝ) (p : α → β → ℝ)
    (hlam : ∀ i, 0 ≤ lam i)
    (hp : ∀ i a, 0 ≤ p i a)
    (hrow : ∀ i, ∑ a : β, p i a = 1)
    (hcol : ∀ a, ∑ i : α, p i a = 1) :
    (- ∑ i : α, lam i * Real.log (lam i) / Real.log 2) ≤
      (- ∑ a : β, (∑ i : α, p i a * lam i) * Real.log (∑ i : α, p i a * lam i) / Real.log 2) := by
  let d : β → ℝ := fun a => ∑ i : α, p i a * lam i
  have hd_nonneg : ∀ a, 0 ≤ d a :=
    fun a => Finset.sum_nonneg (fun i _ => mul_nonneg (hp i a) (hlam i))
  have hpt : ∀ a : β, d a * Real.log (d a) ≤ ∑ i : α, p i a * (lam i * Real.log (lam i)) := by
    intro a
    rcases eq_or_lt_of_le (hd_nonneg a) with h0 | hdpos
    · have hda : d a = 0 := h0.symm
      have hterm0 : ∀ i : α, p i a * lam i = 0 := by
        intro i
        have hle : p i a * lam i ≤ d a :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hp j a) (hlam j)) (Finset.mem_univ i)
        linarith [mul_nonneg (hp i a) (hlam i)]
      have hrhs0 : ∑ i : α, p i a * (lam i * Real.log (lam i)) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [← mul_assoc, hterm0 i, zero_mul]
      rw [hda, zero_mul, hrhs0]
    · have hstep : ∀ i : α,
          p i a * (d a * Real.log (d a)) + p i a * ((Real.log (d a) + 1) * (lam i - d a)) ≤
            p i a * (lam i * Real.log (lam i)) := by
        intro i
        have hadd : p i a * (d a * Real.log (d a)) + p i a * ((Real.log (d a) + 1) * (lam i - d a)) =
            p i a * (d a * Real.log (d a) + (Real.log (d a) + 1) * (lam i - d a)) := by ring
        rw [hadd]
        refine mul_le_mul_of_nonneg_left ?_ (hp i a)
        rcases eq_or_lt_of_le (hlam i) with hl0 | hlpos
        · rw [← hl0, zero_mul]
          have hring : d a * Real.log (d a) + (Real.log (d a) + 1) * (0 - d a) = -d a := by ring
          rw [hring]
          linarith
        · have hle : Real.log (d a / lam i) ≤ d a / lam i - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hdpos hlpos)
          have hmul : Real.log (d a / lam i) * lam i ≤ (d a / lam i - 1) * lam i :=
            mul_le_mul_of_nonneg_right hle hlpos.le
          rw [Real.log_div hdpos.ne' hlpos.ne', sub_mul, sub_mul,
            div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hlpos.ne', mul_one, one_mul] at hmul
          have hring : d a * Real.log (d a) + (Real.log (d a) + 1) * (lam i - d a) =
              Real.log (d a) * lam i + lam i - d a := by ring
          rw [hring, mul_comm (lam i) (Real.log (lam i))]
          linarith
      have hsum_le : ∑ i : α, (p i a * (d a * Real.log (d a)) +
            p i a * ((Real.log (d a) + 1) * (lam i - d a))) ≤
          ∑ i : α, p i a * (lam i * Real.log (lam i)) :=
        Finset.sum_le_sum (fun i _ => hstep i)
      rw [Finset.sum_add_distrib] at hsum_le
      have h1 : ∑ i : α, p i a * (d a * Real.log (d a)) = d a * Real.log (d a) := by
        rw [← Finset.sum_mul, hcol a, one_mul]
      have h2 : ∑ i : α, p i a * ((Real.log (d a) + 1) * (lam i - d a)) = 0 := by
        have hrew : ∑ i : α, p i a * ((Real.log (d a) + 1) * (lam i - d a)) =
            ∑ i : α, (Real.log (d a) + 1) * (p i a * lam i - p i a * d a) :=
          Finset.sum_congr rfl (fun i _ => by ring)
        rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hcol a, one_mul]
        change (Real.log (d a) + 1) * (d a - d a) = 0
        rw [sub_self, mul_zero]
      linarith
  have hsum_main : ∑ a : β, d a * Real.log (d a) ≤ ∑ i : α, lam i * Real.log (lam i) := by
    calc ∑ a : β, d a * Real.log (d a)
        ≤ ∑ a : β, ∑ i : α, p i a * (lam i * Real.log (lam i)) :=
          Finset.sum_le_sum (fun a _ => hpt a)
      _ = ∑ i : α, ∑ a : β, p i a * (lam i * Real.log (lam i)) := Finset.sum_comm
      _ = ∑ i : α, (∑ a : β, p i a) * (lam i * Real.log (lam i)) :=
          Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
      _ = ∑ i : α, lam i * Real.log (lam i) :=
          Finset.sum_congr rfl (fun i _ => by rw [hrow i, one_mul])
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : (∑ a : β, d a * Real.log (d a)) / Real.log 2 ≤
      (∑ i : α, lam i * Real.log (lam i)) / Real.log 2 :=
    div_le_div_of_nonneg_right hsum_main hlog2.le
  rw [Finset.sum_div, Finset.sum_div] at hdiv
  exact neg_le_neg hdiv

lemma c69_unitary_diag_shannon_ge_spectral {α : Type} [Fintype α] [DecidableEq α]
    (H U V : Matrix α α ℂ) (lam : α → ℝ)
    (hlam : ∀ i, 0 ≤ lam i)
    (hU1 : U.conjTranspose * U = 1) (hU2 : U * U.conjTranspose = 1)
    (hV1 : V.conjTranspose * V = 1) (hV2 : V * V.conjTranspose = 1)
    (hH : H = U * Matrix.diagonal (fun i => (lam i : ℂ)) * U.conjTranspose) :
    (- ∑ i : α, lam i * Real.log (lam i) / Real.log 2) ≤
      (- ∑ a : α, ((V.conjTranspose * H * V) a a).re *
        Real.log (((V.conjTranspose * H * V) a a).re) / Real.log 2) := by
  let W : Matrix α α ℂ := U.conjTranspose * V
  have hW1 : W.conjTranspose * W = 1 := by
    calc W.conjTranspose * W
        = V.conjTranspose * U * (U.conjTranspose * V) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = V.conjTranspose * (U * U.conjTranspose) * V := by
          simp only [Matrix.mul_assoc]
      _ = V.conjTranspose * V := by rw [hU2, Matrix.mul_one]
      _ = 1 := hV1
  have hW2 : W * W.conjTranspose = 1 := by
    calc W * W.conjTranspose
        = U.conjTranspose * V * (V.conjTranspose * U) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = U.conjTranspose * (V * V.conjTranspose) * U := by
          simp only [Matrix.mul_assoc]
      _ = U.conjTranspose * U := by rw [hV2, Matrix.mul_one]
      _ = 1 := hU1
  have hmul_star_re : ∀ z : ℂ, (z * star z).re = Complex.normSq z := by
    intro z
    rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hstar_mul_re : ∀ z : ℂ, (star z * z).re = Complex.normSq z := by
    intro z
    rw [mul_comm, hmul_star_re]
  let p : α → α → ℝ := fun i a => Complex.normSq (W i a)
  have hp : ∀ i a, 0 ≤ p i a := fun i a => Complex.normSq_nonneg (W i a)
  have hrow : ∀ i : α, ∑ a : α, p i a = 1 := by
    intro i
    have h1 : ((W * W.conjTranspose) i i).re = ((1 : Matrix α α ℂ) i i).re :=
      congrArg Complex.re (congrFun (congrFun hW2 i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at h1
    calc ∑ a : α, p i a
        = ∑ a : α, (W i a * star (W i a)).re :=
          Finset.sum_congr rfl (fun a _ => (hmul_star_re (W i a)).symm)
      _ = 1 := h1
  have hcol : ∀ a : α, ∑ i : α, p i a = 1 := by
    intro a
    have h1 : ((W.conjTranspose * W) a a).re = ((1 : Matrix α α ℂ) a a).re :=
      congrArg Complex.re (congrFun (congrFun hW1 a) a)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at h1
    calc ∑ i : α, p i a
        = ∑ i : α, (star (W i a) * W i a).re :=
          Finset.sum_congr rfl (fun i _ => (hstar_mul_re (W i a)).symm)
      _ = 1 := h1
  have hdiag : ∀ a : α, ((V.conjTranspose * H * V) a a).re = ∑ i : α, p i a * lam i := by
    intro a
    have hconj : V.conjTranspose * H * V =
        W.conjTranspose * Matrix.diagonal (fun i => (lam i : ℂ)) * W := by
      rw [hH]
      dsimp only [W]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hconj]
    have hentry : (W.conjTranspose * Matrix.diagonal (fun i => (lam i : ℂ)) * W) a a =
        ∑ i : α, star (W i a) * (lam i : ℂ) * W i a := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 1
      rw [Finset.sum_eq_single j]
      · rw [Matrix.diagonal_apply_eq]
      · intro k _ hkj
        simp only [Matrix.diagonal_apply, hkj, ↓reduceIte, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [hentry, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hcomm : star (W i a) * (lam i : ℂ) * W i a = (lam i : ℂ) * (star (W i a) * W i a) := by ring
    rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hstar_mul_re, mul_comm]
  have h1 := c69_doubly_stochastic_shannon_le lam p hlam hp hrow hcol
  refine le_trans h1 (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl (fun a _ => by rw [hdiag a])

lemma c69_double_shannon_le_of_supp_ge {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (n : ℕ) (q : α → β → ℝ) (blkA : α → Fin (n + 1)) (blkB : β → Fin (n + 1))
    (hq0 : ∀ a b, 0 ≤ q a b)
    (hq1 : ∑ a : α, ∑ b : β, q a b = 1)
    (hsupp : ∀ a b, (blkA a).1 + (blkB b).1 < n → q a b = 0)
    (hcardA : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun a => blkA a = k)).card ≤ Nat.choose n k.1 * 2 ^ (n - k.1))
    (hcardB : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun b => blkB b = k)).card ≤ Nat.choose n k.1 * 2 ^ (n - k.1)) :
    (- ∑ a : α, (∑ b : β, q a b) * Real.log (∑ b : β, q a b) / Real.log 2) +
    (- ∑ b : β, (∑ a : α, q a b) * Real.log (∑ a : α, q a b) / Real.log 2) ≤
      3 * (n : ℝ) + 2 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) := by
  let pA : α → ℝ := fun a => ∑ b : β, q a b
  let pB : β → ℝ := fun b => ∑ a : α, q a b
  have hpA0 : ∀ a, 0 ≤ pA a := fun a => Finset.sum_nonneg (fun b _ => hq0 a b)
  have hpB0 : ∀ b, 0 ≤ pB b := fun b => Finset.sum_nonneg (fun a _ => hq0 a b)
  have hpA1 : ∑ a : α, pA a = 1 := hq1
  have hpB1 : ∑ b : β, pB b = 1 := by
    dsimp only [pB]
    rw [Finset.sum_comm]
    exact hq1
  have hA := c69_shannon_le_of_blk_card_choose_mul_two_pow_sub n pA blkA hpA0 hpA1 hcardA
  have hB := c69_shannon_le_of_blk_card_choose_mul_two_pow_sub n pB blkB hpB0 hpB1 hcardB
  have hEA : ∑ a : α, pA a * ((blkA a).1 : ℝ) =
      ∑ a : α, ∑ b : β, q a b * ((blkA a).1 : ℝ) :=
    Finset.sum_congr rfl (fun a _ => by dsimp only [pA]; rw [Finset.sum_mul])
  have hEB : ∑ b : β, pB b * ((blkB b).1 : ℝ) =
      ∑ a : α, ∑ b : β, q a b * ((blkB b).1 : ℝ) := by
    calc ∑ b : β, pB b * ((blkB b).1 : ℝ)
        = ∑ b : β, ∑ a : α, q a b * ((blkB b).1 : ℝ) :=
          Finset.sum_congr rfl (fun b _ => by dsimp only [pB]; rw [Finset.sum_mul])
      _ = ∑ a : α, ∑ b : β, q a b * ((blkB b).1 : ℝ) := Finset.sum_comm
  have hEge : (n : ℝ) ≤ ∑ a : α, pA a * ((blkA a).1 : ℝ) + ∑ b : β, pB b * ((blkB b).1 : ℝ) := by
    rw [hEA, hEB, ← Finset.sum_add_distrib]
    have hpt : ∀ a : α, ∀ b : β,
        q a b * (n : ℝ) ≤ q a b * ((blkA a).1 : ℝ) + q a b * ((blkB b).1 : ℝ) := by
      intro a b
      by_cases hlt : (blkA a).1 + (blkB b).1 < n
      · rw [hsupp a b hlt, zero_mul, zero_mul, zero_mul, add_zero]
      · have hge_nat : n ≤ (blkA a).1 + (blkB b).1 := Nat.le_of_not_lt hlt
        have hge : (n : ℝ) ≤ ((blkA a).1 : ℝ) + ((blkB b).1 : ℝ) := by
          rw [← Nat.cast_add]
          exact Nat.cast_le.mpr hge_nat
        have hmul := mul_le_mul_of_nonneg_left hge (hq0 a b)
        linarith
    have hsum : ∑ a : α, ∑ b : β, q a b * (n : ℝ) ≤
        ∑ a : α, (∑ b : β, q a b * ((blkA a).1 : ℝ) + ∑ b : β, q a b * ((blkB b).1 : ℝ)) := by
      refine Finset.sum_le_sum (fun a _ => ?_)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun b _ => hpt a b)
    have hlhs : ∑ a : α, ∑ b : β, q a b * (n : ℝ) = (n : ℝ) := by
      calc ∑ a : α, ∑ b : β, q a b * (n : ℝ)
          = ∑ a : α, (∑ b : β, q a b) * (n : ℝ) :=
            Finset.sum_congr rfl (fun a _ => by rw [Finset.sum_mul])
        _ = (∑ a : α, ∑ b : β, q a b) * (n : ℝ) := by rw [Finset.sum_mul]
        _ = (n : ℝ) := by rw [hq1, one_mul]
    linarith
  linarith

lemma c69_unitary_normSq_sum_eq {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (M : Matrix α β ℂ) (VA : Matrix α α ℂ) (VB : Matrix β β ℂ)
    (hVA2 : VA * VA.conjTranspose = 1) (hVB2 : VB * VB.conjTranspose = 1) :
    ∑ a : α, ∑ b : β, Complex.normSq ((VA.conjTranspose * M * VB) a b) =
      ∑ a : α, ∑ b : β, Complex.normSq (M a b) := by
  have hmul_star_re : ∀ z : ℂ, (z * star z).re = Complex.normSq z := by
    intro z
    rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hstar_mul_re : ∀ z : ℂ, (star z * z).re = Complex.normSq z := by
    intro z
    rw [mul_comm, hmul_star_re]
  have hright : ∀ (X : Matrix α β ℂ) (a : α),
      ∑ b : β, Complex.normSq ((X * VB) a b) = ∑ b : β, Complex.normSq (X a b) := by
    intro X a
    let Y : Matrix α β ℂ := X * VB
    have hmat : Y * Y.conjTranspose = X * X.conjTranspose := by
      dsimp only [Y]
      rw [Matrix.conjTranspose_mul]
      calc X * VB * (VB.conjTranspose * X.conjTranspose)
          = X * (VB * VB.conjTranspose) * X.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = X * X.conjTranspose := by rw [hVB2, Matrix.mul_one]
    have hre := congrArg Complex.re (congrFun (congrFun hmat a) a)
    rw [Matrix.mul_apply, Matrix.mul_apply] at hre
    simp only [Matrix.conjTranspose_apply, Complex.re_sum] at hre
    calc ∑ b : β, Complex.normSq (Y a b)
        = ∑ b : β, (Y a b * star (Y a b)).re :=
          Finset.sum_congr rfl (fun b _ => (hmul_star_re (Y a b)).symm)
      _ = ∑ b : β, (X a b * star (X a b)).re := hre
      _ = ∑ b : β, Complex.normSq (X a b) :=
          Finset.sum_congr rfl (fun b _ => hmul_star_re (X a b))
  have hleft : ∀ (b : β),
      ∑ a : α, Complex.normSq ((VA.conjTranspose * M) a b) = ∑ a : α, Complex.normSq (M a b) := by
    intro b
    let Z : Matrix α β ℂ := VA.conjTranspose * M
    have hmat : Z.conjTranspose * Z = M.conjTranspose * M := by
      dsimp only [Z]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc M.conjTranspose * VA * (VA.conjTranspose * M)
          = M.conjTranspose * (VA * VA.conjTranspose) * M := by simp only [Matrix.mul_assoc]
        _ = M.conjTranspose * M := by rw [hVA2, Matrix.mul_one]
    have hre := congrArg Complex.re (congrFun (congrFun hmat b) b)
    rw [Matrix.mul_apply, Matrix.mul_apply] at hre
    simp only [Matrix.conjTranspose_apply, Complex.re_sum] at hre
    calc ∑ a : α, Complex.normSq (Z a b)
        = ∑ a : α, (star (Z a b) * Z a b).re :=
          Finset.sum_congr rfl (fun a _ => (hstar_mul_re (Z a b)).symm)
      _ = ∑ a : α, (star (M a b) * M a b).re := hre
      _ = ∑ a : α, Complex.normSq (M a b) :=
          Finset.sum_congr rfl (fun a _ => hstar_mul_re (M a b))
  calc ∑ a : α, ∑ b : β, Complex.normSq ((VA.conjTranspose * M * VB) a b)
      = ∑ a : α, ∑ b : β, Complex.normSq ((VA.conjTranspose * M) a b) :=
        Finset.sum_congr rfl (fun a _ => hright (VA.conjTranspose * M) a)
    _ = ∑ b : β, ∑ a : α, Complex.normSq ((VA.conjTranspose * M) a b) := Finset.sum_comm
    _ = ∑ b : β, ∑ a : α, Complex.normSq (M a b) :=
        Finset.sum_congr rfl (fun b _ => hleft b)
    _ = ∑ a : α, ∑ b : β, Complex.normSq (M a b) := Finset.sum_comm

lemma c69_double_flag_vanish_ge {α β : Type} [Fintype α] [Fintype β]
    (n : ℕ) (VA KA : Matrix α α ℂ) (VB KB : Matrix β β ℂ) (T : Matrix α β ℂ)
    (wA blkA : α → Fin (n + 1)) (wB blkB : β → Fin (n + 1))
    (hA : ∀ y x, (blkA y).1 < (wA x).1 → (VA.conjTranspose * KA) y x = 0)
    (hB : ∀ y x, (blkB y).1 < (wB x).1 → (VB.conjTranspose * KB) y x = 0)
    (hT : ∀ x y, (wA x).1 + (wB y).1 < n → T x y = 0) :
    ∀ a b, (blkA a).1 + (blkB b).1 < n →
      (VA.conjTranspose * (KA * T * KB.transpose) * VB.conjTranspose.transpose) a b = 0 := by
  intro a b hab
  have hmat : VA.conjTranspose * (KA * T * KB.transpose) * VB.conjTranspose.transpose =
      (VA.conjTranspose * KA) * T * (VB.conjTranspose * KB).transpose := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hmat, Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun y _ => ?_)
  rw [Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hBy : (blkB b).1 < (wB y).1
  · rw [hB b y hBy, mul_zero]
  · have hsum0 : ∑ x : α, (VA.conjTranspose * KA) a x * T x y = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      by_cases hAx : (blkA a).1 < (wA x).1
      · rw [hA a x hAx, zero_mul]
      · have hxy : (wA x).1 + (wB y).1 < n := by omega
        rw [hT x y hxy, mul_zero]
    rw [hsum0, zero_mul]

lemma c69_sum_gram_spectral_nonneg {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [Fintype γ]
    (M : γ → Matrix α β ℂ) (U : Matrix α α ℂ) (lam : α → ℝ)
    (hU1 : U.conjTranspose * U = 1)
    (hH : ∑ c : γ, M c * (M c).conjTranspose =
      U * Matrix.diagonal (fun i => (lam i : ℂ)) * U.conjTranspose) :
    ∀ i : α, 0 ≤ lam i := by
  intro i
  let N : γ → Matrix α β ℂ := fun c => U.conjTranspose * M c
  have hdiag : Matrix.diagonal (fun j => (lam j : ℂ)) = ∑ c : γ, N c * (N c).conjTranspose := by
    calc Matrix.diagonal (fun j => (lam j : ℂ))
        = (U.conjTranspose * U) * Matrix.diagonal (fun j => (lam j : ℂ)) * (U.conjTranspose * U) := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = U.conjTranspose * (U * Matrix.diagonal (fun j => (lam j : ℂ)) * U.conjTranspose) * U := by
          simp only [Matrix.mul_assoc]
      _ = U.conjTranspose * (∑ c : γ, M c * (M c).conjTranspose) * U := by rw [← hH]
      _ = (∑ c : γ, U.conjTranspose * (M c * (M c).conjTranspose)) * U := by rw [Finset.mul_sum]
      _ = ∑ c : γ, U.conjTranspose * (M c * (M c).conjTranspose) * U := by rw [Finset.sum_mul]
      _ = ∑ c : γ, N c * (N c).conjTranspose :=
          Finset.sum_congr rfl (fun c _ => by
            dsimp only [N]
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc])
  have hsum_apply : ∀ (s : Finset γ) (f : γ → Matrix α α ℂ) (a b : α),
      (∑ c ∈ s, f c) a b = ∑ c ∈ s, f c a b := by
    intro s f a b
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, Matrix.zero_apply]
    | cons x s _hx ih => simp only [Finset.sum_cons, Matrix.add_apply, ih]
  have hre : lam i = ((∑ c : γ, N c * (N c).conjTranspose) i i).re := by
    have h1 := congrArg Complex.re (congrFun (congrFun hdiag i) i)
    rw [Matrix.diagonal_apply_eq, Complex.ofReal_re] at h1
    exact h1
  rw [hre, hsum_apply Finset.univ (fun c => N c * (N c).conjTranspose) i i, Complex.re_sum]
  refine Finset.sum_nonneg (fun c _ => ?_)
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg (fun b _ => ?_)
  have hsq : (N c i b * star (N c i b)).re = Complex.normSq (N c i b) := by
    rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [hsq]
  exact Complex.normSq_nonneg (N c i b)

lemma c69_tripartite_double_gram_spectral_le_of_supp_ge {α β γ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    (n : ℕ) (M : γ → Matrix α β ℂ)
    (UA VA : Matrix α α ℂ) (UB VB : Matrix β β ℂ)
    (lamA : α → ℝ) (lamB : β → ℝ)
    (blkA : α → Fin (n + 1)) (blkB : β → Fin (n + 1))
    (hUA1 : UA.conjTranspose * UA = 1) (hUA2 : UA * UA.conjTranspose = 1)
    (hUB1 : UB.conjTranspose * UB = 1) (hUB2 : UB * UB.conjTranspose = 1)
    (hVA1 : VA.conjTranspose * VA = 1) (hVA2 : VA * VA.conjTranspose = 1)
    (hVB1 : VB.conjTranspose * VB = 1) (hVB2 : VB * VB.conjTranspose = 1)
    (hHA : ∑ c : γ, M c * (M c).conjTranspose =
      UA * Matrix.diagonal (fun i => (lamA i : ℂ)) * UA.conjTranspose)
    (hHB : ∑ c : γ, (M c).transpose * (M c).transpose.conjTranspose =
      UB * Matrix.diagonal (fun j => (lamB j : ℂ)) * UB.conjTranspose)
    (hnorm : ∑ c : γ, ∑ a : α, ∑ b : β, Complex.normSq (M c a b) = 1)
    (hsupp : ∀ c a b, (blkA a).1 + (blkB b).1 < n →
      (VA.conjTranspose * M c * VB.conjTranspose.transpose) a b = 0)
    (hcardA : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun a => blkA a = k)).card ≤ Nat.choose n k.1 * 2 ^ (n - k.1))
    (hcardB : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun b => blkB b = k)).card ≤ Nat.choose n k.1 * 2 ^ (n - k.1)) :
    (- ∑ i : α, lamA i * Real.log (lamA i) / Real.log 2) +
    (- ∑ j : β, lamB j * Real.log (lamB j) / Real.log 2) ≤
      3 * (n : ℝ) + 2 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) := by
  have hlamA : ∀ i, 0 ≤ lamA i := c69_sum_gram_spectral_nonneg M UA lamA hUA1 hHA
  have hlamB : ∀ j, 0 ≤ lamB j :=
    c69_sum_gram_spectral_nonneg (fun c => (M c).transpose) UB lamB hUB1 hHB
  let PA : Matrix α α ℂ := VA.conjTranspose.transpose
  let QB : Matrix β β ℂ := VB.conjTranspose.transpose
  have hPA_ct : PA.conjTranspose = VA.transpose := by
    ext i j
    simp only [PA, Matrix.conjTranspose_apply, Matrix.transpose_apply, star_star]
  have hPA2 : PA * PA.conjTranspose = 1 := by
    rw [hPA_ct]
    dsimp only [PA]
    rw [← Matrix.transpose_mul, hVA2, Matrix.transpose_one]
  have hQB_ct : QB.conjTranspose = VB.transpose := by
    ext i j
    simp only [QB, Matrix.conjTranspose_apply, Matrix.transpose_apply, star_star]
  have hQB2 : QB * QB.conjTranspose = 1 := by
    rw [hQB_ct]
    dsimp only [QB]
    rw [← Matrix.transpose_mul, hVB2, Matrix.transpose_one]
  let N : γ → Matrix α β ℂ := fun c => VA.conjTranspose * M c * QB
  let q : α → β → ℝ := fun a b => ∑ c : γ, Complex.normSq (N c a b)
  have hq0 : ∀ a b, 0 ≤ q a b :=
    fun a b => Finset.sum_nonneg (fun c _ => Complex.normSq_nonneg (N c a b))
  have hq1 : ∑ a : α, ∑ b : β, q a b = 1 := by
    calc ∑ a : α, ∑ b : β, q a b
        = ∑ a : α, ∑ c : γ, ∑ b : β, Complex.normSq (N c a b) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ c : γ, ∑ a : α, ∑ b : β, Complex.normSq (N c a b) := Finset.sum_comm
      _ = ∑ c : γ, ∑ a : α, ∑ b : β, Complex.normSq (M c a b) :=
          Finset.sum_congr rfl (fun c _ => c69_unitary_normSq_sum_eq (M c) VA QB hVA2 hQB2)
      _ = 1 := hnorm
  have hqsupp : ∀ a b, (blkA a).1 + (blkB b).1 < n → q a b = 0 := by
    intro a b h
    refine Finset.sum_eq_zero (fun c _ => ?_)
    dsimp only [N, QB]
    rw [hsupp c a b h]
    exact Complex.normSq_zero
  have hNt : ∀ c : γ, (N c).transpose = VB.conjTranspose * (M c).transpose * PA := by
    intro c
    dsimp only [N, QB, PA]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hmatA : VA.conjTranspose * (∑ c : γ, M c * (M c).conjTranspose) * VA =
      ∑ c : γ, N c * (N c).conjTranspose := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    dsimp only [N]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc VA.conjTranspose * (M c * (M c).conjTranspose) * VA
        = VA.conjTranspose * (M c * (QB * QB.conjTranspose) * (M c).conjTranspose) * VA := by
          rw [hQB2, Matrix.mul_one]
      _ = VA.conjTranspose * M c * QB * (QB.conjTranspose * ((M c).conjTranspose * VA)) := by
          simp only [Matrix.mul_assoc]
  have hmatB : VB.conjTranspose * (∑ c : γ, (M c).transpose * (M c).transpose.conjTranspose) * VB =
      ∑ c : γ, (N c).transpose * (N c).transpose.conjTranspose := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hNt c, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc VB.conjTranspose * ((M c).transpose * (M c).transpose.conjTranspose) * VB
        = VB.conjTranspose * ((M c).transpose * (PA * PA.conjTranspose) * (M c).transpose.conjTranspose) * VB := by
          rw [hPA2, Matrix.mul_one]
      _ = VB.conjTranspose * (M c).transpose * PA * (PA.conjTranspose * ((M c).transpose.conjTranspose * VB)) := by
          simp only [Matrix.mul_assoc]
  have hsum_apply : ∀ {δ : Type} (s : Finset γ) (f : γ → Matrix δ δ ℂ) (i j : δ),
      (∑ c ∈ s, f c) i j = ∑ c ∈ s, f c i j := by
    intro δ s f i j
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, Matrix.zero_apply]
    | cons x s _hx ih => simp only [Finset.sum_cons, Matrix.add_apply, ih]
  have hdiagA : ∀ a : α,
      ((VA.conjTranspose * (∑ c : γ, M c * (M c).conjTranspose) * VA) a a).re = ∑ b : β, q a b := by
    intro a
    rw [hmatA, hsum_apply Finset.univ (fun c => N c * (N c).conjTranspose) a a, Complex.re_sum]
    have hterm : ∀ c : γ, ((N c * (N c).conjTranspose) a a).re = ∑ b : β, Complex.normSq (N c a b) := by
      intro c
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      ring
    calc ∑ c : γ, ((N c * (N c).conjTranspose) a a).re
        = ∑ c : γ, ∑ b : β, Complex.normSq (N c a b) := Finset.sum_congr rfl (fun c _ => hterm c)
      _ = ∑ b : β, ∑ c : γ, Complex.normSq (N c a b) := Finset.sum_comm
  have hdiagB : ∀ b : β,
      ((VB.conjTranspose * (∑ c : γ, (M c).transpose * (M c).transpose.conjTranspose) * VB) b b).re =
        ∑ a : α, q a b := by
    intro b
    rw [hmatB, hsum_apply Finset.univ (fun c => (N c).transpose * (N c).transpose.conjTranspose) b b,
      Complex.re_sum]
    have hterm : ∀ c : γ,
        (((N c).transpose * (N c).transpose.conjTranspose) b b).re = ∑ a : α, Complex.normSq (N c a b) := by
      intro c
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      ring
    calc ∑ c : γ, (((N c).transpose * (N c).transpose.conjTranspose) b b).re
        = ∑ c : γ, ∑ a : α, Complex.normSq (N c a b) := Finset.sum_congr rfl (fun c _ => hterm c)
      _ = ∑ a : α, ∑ c : γ, Complex.normSq (N c a b) := Finset.sum_comm
  have hA := c69_unitary_diag_shannon_ge_spectral
    (∑ c : γ, M c * (M c).conjTranspose) UA VA lamA hlamA hUA1 hUA2 hVA1 hVA2 hHA
  have hB := c69_unitary_diag_shannon_ge_spectral
    (∑ c : γ, (M c).transpose * (M c).transpose.conjTranspose) UB VB lamB hlamB hUB1 hUB2 hVB1 hVB2 hHB
  have hA' : (- ∑ i : α, lamA i * Real.log (lamA i) / Real.log 2) ≤
      (- ∑ a : α, (∑ b : β, q a b) * Real.log (∑ b : β, q a b) / Real.log 2) := by
    refine le_trans hA (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl (fun a _ => by rw [hdiagA a])
  have hB' : (- ∑ j : β, lamB j * Real.log (lamB j) / Real.log 2) ≤
      (- ∑ b : β, (∑ a : α, q a b) * Real.log (∑ a : α, q a b) / Real.log 2) := by
    refine le_trans hB (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl (fun b _ => by rw [hdiagB b])
  have hcomb := c69_double_shannon_le_of_supp_ge n q blkA blkB hq0 hq1 hqsupp hcardA hcardB
  linarith

lemma c70_sum_choose_mul_two_pow_sub (n : ℕ) :
    ∑ k : Fin (n + 1), Nat.choose n k.1 * 2 ^ (n - k.1) = 3 ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun k => Nat.choose n k * 2 ^ (n - k))]
  have h := add_pow (1 : ℕ) 2 n
  simp only [one_pow, one_mul, Nat.cast_id] at h
  have h12 : (1 : ℕ) + 2 = 3 := rfl
  rw [h12] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma c70_card_singStep {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {n : ℕ} (f : α → Fin (n + 1)) (g : β → Bool)
    (hgT : (Finset.univ.filter (fun b => g b = true)).card = 1)
    (hgF : (Finset.univ.filter (fun b => g b = false)).card = 2)
    (hf : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun a => f a = k)).card = Nat.choose n k.1 * 2 ^ (n - k.1)) :
    ∀ k : Fin (n + 2),
      (Finset.univ.filter (fun p : α × β => c67_singStep f g p = k)).card =
        Nat.choose (n + 1) k.1 * 2 ^ (n + 1 - k.1) := by
  intro k
  by_cases hk0 : k.1 = 0
  · have hset : Finset.univ.filter (fun p : α × β => c67_singStep f g p = k) =
        (Finset.univ.filter (fun a => f a = 0)) ×ˢ
          (Finset.univ.filter (fun b => g b = false)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      simp only [c67_singStep]
      split_ifs with hgb
      · simp only [hgb, Bool.true_eq_false, and_false, iff_false, Fin.ext_iff, Fin.val_succ, hk0]
        omega
      · have hgb' : g b = false := Bool.eq_false_iff.mpr hgb
        simp only [hgb', and_true, Fin.ext_iff, Fin.val_castSucc, Fin.val_zero, hk0]
    rw [hset, Finset.card_product, hf 0, hgF, hk0]
    simp only [Fin.val_zero, Nat.choose_zero_right, one_mul, Nat.sub_zero, pow_succ]
  · by_cases hkl : k.1 = n + 1
    · have hset : Finset.univ.filter (fun p : α × β => c67_singStep f g p = k) =
          (Finset.univ.filter (fun a => f a = Fin.last n)) ×ˢ
            (Finset.univ.filter (fun b => g b = true)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
        simp only [c67_singStep]
        split_ifs with hgb
        · simp only [hgb, and_true, Fin.ext_iff, Fin.val_succ, Fin.val_last, hkl]
          omega
        · have hgb' : g b = false := Bool.eq_false_iff.mpr hgb
          simp only [hgb', Bool.false_eq_true, and_false, iff_false, Fin.ext_iff,
            Fin.val_castSucc, hkl]
          have := (f a).2
          omega
      rw [hset, Finset.card_product, hf (Fin.last n), hgT, hkl]
      simp only [Fin.val_last, Nat.choose_self, Nat.sub_self, pow_zero, mul_one]
    · set m := k.1 - 1
      have hkm : k.1 = m + 1 := by omega
      have hmn : m < n := by omega
      have hset : Finset.univ.filter (fun p : α × β => c67_singStep f g p = k) =
          ((Finset.univ.filter (fun a => f a = ⟨m, by omega⟩)) ×ˢ
            (Finset.univ.filter (fun b => g b = true))) ∪
          ((Finset.univ.filter (fun a => f a = ⟨m + 1, by omega⟩)) ×ˢ
            (Finset.univ.filter (fun b => g b = false))) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_product]
        simp only [c67_singStep]
        split_ifs with hgb
        · simp only [hgb, Bool.true_eq_false, and_false, or_false, and_true, Fin.ext_iff,
            Fin.val_succ, hkm]
          omega
        · have hgb' : g b = false := Bool.eq_false_iff.mpr hgb
          simp only [hgb', Bool.false_eq_true, and_false, false_or, and_true, Fin.ext_iff,
            Fin.val_castSucc, hkm]
      have hdisj : Disjoint
          ((Finset.univ.filter (fun a => f a = ⟨m, by omega⟩)) ×ˢ
            (Finset.univ.filter (fun b => g b = true)))
          ((Finset.univ.filter (fun a => f a = ⟨m + 1, by omega⟩)) ×ˢ
            (Finset.univ.filter (fun b => g b = false))) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        rw [hp1.2] at hp2
        exact Bool.noConfusion hp2.2
      rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
        hf ⟨m, by omega⟩, hf ⟨m + 1, by omega⟩, hgT, hgF, hkm]
      have hsub : n - m = (n - (m + 1)) + 1 := by omega
      have hsub2 : n + 1 - (m + 1) = n - m := by omega
      rw [hsub2, Nat.choose_succ_succ, hsub, pow_succ]
      ring

lemma c70_re_mul_star (z : ℂ) : (z * star z).re = Complex.normSq z := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

lemma c70_unitary_diag_sum_eq {α : Type*} [Fintype α] [DecidableEq α]
    (H U Q : Matrix α α ℂ) (d₁ d₂ : α → ℝ)
    (hU1 : U.conjTranspose * U = 1) (hU2 : U * U.conjTranspose = 1)
    (hQ1 : Q.conjTranspose * Q = 1) (hQ2 : Q * Q.conjTranspose = 1)
    (hH1 : H = U * Matrix.diagonal (fun i => (d₁ i : ℂ)) * U.conjTranspose)
    (hH2 : H = Q * Matrix.diagonal (fun i => (d₂ i : ℂ)) * Q.conjTranspose)
    (g : ℝ → ℝ) :
    ∑ i : α, g (d₁ i) = ∑ i : α, g (d₂ i) := by
  classical
  let W : Matrix α α ℂ := U.conjTranspose * Q
  have hW2 : W * W.conjTranspose = 1 := by
    change (U.conjTranspose * Q) * (U.conjTranspose * Q).conjTranspose = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q, hQ2, Matrix.one_mul, hU1]
  have hW1 : W.conjTranspose * W = 1 := by
    change (U.conjTranspose * Q).conjTranspose * (U.conjTranspose * Q) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU2, Matrix.one_mul, hQ1]
  have hcomm : Matrix.diagonal (fun i => (d₁ i : ℂ)) * W =
      W * Matrix.diagonal (fun i => (d₂ i : ℂ)) := by
    calc Matrix.diagonal (fun i => (d₁ i : ℂ)) * W
        = (U.conjTranspose * U) * Matrix.diagonal (fun i => (d₁ i : ℂ)) * (U.conjTranspose * Q) := by
            rw [hU1, Matrix.one_mul]
      _ = U.conjTranspose * (U * Matrix.diagonal (fun i => (d₁ i : ℂ)) * U.conjTranspose) * Q := by
            simp only [Matrix.mul_assoc]
      _ = U.conjTranspose * (Q * Matrix.diagonal (fun i => (d₂ i : ℂ)) * Q.conjTranspose) * Q := by
            rw [← hH1, hH2]
      _ = (U.conjTranspose * Q) * Matrix.diagonal (fun i => (d₂ i : ℂ)) * (Q.conjTranspose * Q) := by
            simp only [Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun i => (d₂ i : ℂ)) := by
            rw [hQ1, Matrix.mul_one]
  have hzero : ∀ i j : α, d₁ i ≠ d₂ j → W i j = 0 := by
    intro i j hne
    have hij := congr_fun (congr_fun hcomm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hsub : ((d₁ i : ℂ) - (d₂ j : ℂ)) * W i j = 0 := by linear_combination hij
    have hdiff : (d₁ i : ℂ) - (d₂ j : ℂ) ≠ 0 := by
      intro h0; exact hne (Complex.ofReal_injective (sub_eq_zero.mp h0))
    exact (mul_eq_zero.mp hsub).resolve_left hdiff
  have hcard : ∀ μ : ℝ,
      (Finset.univ.filter (fun i => d₁ i = μ)).card =
      (Finset.univ.filter (fun j => d₂ j = μ)).card := by
    intro μ
    let S₁ := Finset.univ.filter (fun i => d₁ i = μ)
    let S₂ := Finset.univ.filter (fun j => d₂ j = μ)
    have hrow : ∀ i ∈ S₁, ∑ j ∈ S₂, Complex.normSq (W i j) = 1 := by
      intro i hi
      have hi' : d₁ i = μ := (Finset.mem_filter.mp hi).2
      rw [Finset.sum_subset (Finset.subset_univ S₂) (fun j _ hj => by
        have hj' : d₂ j ≠ μ := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        rw [hzero i j (by rw [hi']; exact Ne.symm hj'), map_zero])]
      have h1 := congr_arg Complex.re (congr_fun (congr_fun hW2 i) i)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, Complex.re_sum] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => (c70_re_mul_star (W i j)).symm
    have hcol : ∀ j ∈ S₂, ∑ i ∈ S₁, Complex.normSq (W i j) = 1 := by
      intro j hj
      have hj' : d₂ j = μ := (Finset.mem_filter.mp hj).2
      rw [Finset.sum_subset (Finset.subset_univ S₁) (fun i _ hi => by
        have hi' : d₁ i ≠ μ := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        rw [hzero i j (by rw [hj']; exact hi'), map_zero])]
      have h1 := congr_arg Complex.re (congr_fun (congr_fun hW1 j) j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, Complex.re_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, c70_re_mul_star]
    have hsum1 : ∑ i ∈ S₁, ∑ j ∈ S₂, Complex.normSq (W i j) = (S₁.card : ℝ) := by
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum2 : ∑ j ∈ S₂, ∑ i ∈ S₁, Complex.normSq (W i j) = (S₂.card : ℝ) := by
      rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_comm] at hsum1
    exact_mod_cast hsum1.symm.trans hsum2
  let vals : Finset ℝ := Finset.univ.image d₁ ∪ Finset.univ.image d₂
  have h1 : ∑ i : α, g (d₁ i) =
      ∑ μ ∈ vals, ((Finset.univ.filter (fun i => d₁ i = μ)).card : ℝ) * g μ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := d₁) (t := vals)
      (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem d₁ (Finset.mem_univ i)))]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ i : α, g (d₂ i) =
      ∑ μ ∈ vals, ((Finset.univ.filter (fun i => d₂ i = μ)).card : ℝ) * g μ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := d₂) (t := vals)
      (fun i _ => Finset.mem_union_right _ (Finset.mem_image_of_mem d₂ (Finset.mem_univ i)))]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hcard μ]

lemma c71_w0_card : ∀ (n : ℕ) (k : Fin (n + 1)),
    (Finset.univ.filter (fun x : Fin (powDim4 c67_dE n 0) => c67_w0 n x = k)).card =
      Nat.choose n k.1 * 2 ^ (n - k.1)
  | 0, k => by
      have hk : k = 0 := Fin.ext (by omega)
      subst hk
      decide
  | n + 1, k => by
      have h1 : (Finset.univ.filter (fun x : Fin (powDim4 c67_dE (n + 1) 0) =>
          c67_w0 (n + 1) x = k)).card =
        (Finset.univ.filter (fun p : Fin (powDim4 c67_dE n 0) × Fin (c67_dE 0) =>
          c67_singStep (c67_w0 n) c67_g0 p = k)).card :=
        c67_card_filter_equiv finProdFinEquiv.symm (fun p => c67_singStep (c67_w0 n) c67_g0 p = k)
      rw [h1]
      exact c70_card_singStep (c67_w0 n) c67_g0 (by decide) (by decide) (c71_w0_card n) k

lemma c71_w2_card : ∀ (n : ℕ) (k : Fin (n + 1)),
    (Finset.univ.filter (fun x : Fin (powDim4 c67_dE n 2) => c67_w2 n x = k)).card =
      Nat.choose n k.1 * 2 ^ (n - k.1)
  | 0, k => by
      have hk : k = 0 := Fin.ext (by omega)
      subst hk
      decide
  | n + 1, k => by
      have h1 : (Finset.univ.filter (fun x : Fin (powDim4 c67_dE (n + 1) 2) =>
          c67_w2 (n + 1) x = k)).card =
        (Finset.univ.filter (fun p : Fin (powDim4 c67_dE n 2) × Fin (c67_dE 2) =>
          c67_singStep (c67_w2 n) c67_g2 p = k)).card :=
        c67_card_filter_equiv finProdFinEquiv.symm (fun p => c67_singStep (c67_w2 n) c67_g2 p = k)
      rw [h1]
      exact c70_card_singStep (c67_w2 n) c67_g2 (by decide) (by decide) (c71_w2_card n) k

lemma c71_shannon_le_log_card {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    - ∑ i, p i * Real.log (p i) / Real.log 2 ≤
      Real.log (Fintype.card α : ℝ) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_pos : 0 < Fintype.card α := by
    by_contra h0
    have h0' : Fintype.card α = 0 := by omega
    have hemp : IsEmpty α := Fintype.card_eq_zero_iff.mp h0'
    rw [Finset.univ_eq_empty_iff.mpr hemp, Finset.sum_empty] at hsum
    linarith
  set N : ℝ := (Fintype.card α : ℝ)
  have hN : 0 < N := by positivity
  have hterm : ∀ i : α, -(p i * Real.log (p i)) ≤ p i * Real.log N + (1 / N - p i) := by
    intro i
    rcases eq_or_lt_of_le (hp0 i) with hi0 | hipos
    · rw [← hi0]; simp only [zero_mul, neg_zero, sub_zero, zero_add]; positivity
    · have hdiv : 0 < (1 / N) / p i := by positivity
      have hle := Real.log_le_sub_one_of_pos hdiv
      have hmul := mul_le_mul_of_nonneg_left hle hipos.le
      have hrhs : p i * ((1 / N) / p i - 1) = 1 / N - p i := by field_simp
      have hlhs : Real.log ((1 / N) / p i) = -Real.log N - Real.log (p i) := by
        rw [Real.log_div (by positivity) hipos.ne', Real.log_div one_ne_zero hN.ne', Real.log_one]
        ring
      rw [hlhs, hrhs] at hmul
      linarith
  have hsum_le : - ∑ i : α, p i * Real.log (p i) ≤ Real.log N := by
    calc - ∑ i : α, p i * Real.log (p i)
        = ∑ i : α, -(p i * Real.log (p i)) := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ i : α, (p i * Real.log N + (1 / N - p i)) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (∑ i : α, p i) * Real.log N + ((Fintype.card α : ℝ) * (1 / N) - ∑ i : α, p i) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Real.log N := by rw [hsum]; dsimp only [N]; field_simp; ring
  have hrew : - ∑ i : α, p i * Real.log (p i) / Real.log 2 =
      (- ∑ i : α, p i * Real.log (p i)) / Real.log 2 := by
    rw [← Finset.sum_div, neg_div]
  rw [hrew]
  exact div_le_div_of_nonneg_right hsum_le hlog2.le

lemma c71_reindex_spectral {d : Fin 4 → ℕ} (F : Tensor 4 d) (L : Finset (Fin 4))
    {α : Type*} [Fintype α] [DecidableEq α] (e : ((s : L) → Fin (d s.1)) ≃ α) :
    ∃ (U : Matrix α α ℂ) (lam : α → ℝ),
      U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
      Matrix.reindex e e (reducedDensityMatrix F L) =
        U * Matrix.diagonal (fun a => (lam a : ℂ)) * U.conjTranspose ∧
      cutEntropy F L = - ∑ a : α, lam a * Real.log (lam a) / Real.log 2 := by
  have hH := reducedDensityMatrix_isHermitian F L
  have hspec := c68_herm_spectral_eq hH
  let U₀ : Matrix ((s : L) → Fin (d s.1)) ((s : L) → Fin (d s.1)) ℂ := hH.eigenvectorUnitary.1
  have hre_ct : ∀ M : Matrix ((s : L) → Fin (d s.1)) ((s : L) → Fin (d s.1)) ℂ,
      (Matrix.reindex e e M).conjTranspose = Matrix.reindex e e M.conjTranspose := fun M => by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hre_mul : ∀ A B : Matrix ((s : L) → Fin (d s.1)) ((s : L) → Fin (d s.1)) ℂ,
      Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := fun A B => by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm (fun k => A (e.symm a) k * B k (e.symm b))).symm
  have hre_one : Matrix.reindex e e (1 : Matrix ((s : L) → Fin (d s.1)) ((s : L) → Fin (d s.1)) ℂ) = 1 := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
    · have hne : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
      simp only [eq_false hab, eq_false hne, ↓reduceIte]
  refine ⟨Matrix.reindex e e U₀, fun a => hH.eigenvalues (e.symm a), ?_, ?_, ?_, ?_⟩
  · rw [hre_ct, ← hre_mul, hspec.2.1, hre_one]
  · rw [hre_ct, ← hre_mul, hspec.1, hre_one]
  · calc Matrix.reindex e e (reducedDensityMatrix F L)
        = Matrix.reindex e e (U₀ * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * U₀.conjTranspose) :=
            congrArg (Matrix.reindex e e) hspec.2.2
      _ = Matrix.reindex e e U₀ * Matrix.reindex e e (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) *
            (Matrix.reindex e e U₀).conjTranspose := by
            rw [hre_mul, hre_mul, ← hre_ct]
      _ = Matrix.reindex e e U₀ * Matrix.diagonal (fun a => (hH.eigenvalues (e.symm a) : ℂ)) *
            (Matrix.reindex e e U₀).conjTranspose := by
            have hdiag : Matrix.reindex e e (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) =
                Matrix.diagonal (fun a => (hH.eigenvalues (e.symm a) : ℂ)) := by
              ext a b
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
              by_cases hab : a = b
              · subst hab; simp only [↓reduceIte]
              · have hne : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
                simp only [eq_false hab, eq_false hne, ↓reduceIte]
            rw [hdiag]
  · dsimp only [cutEntropy]
    congr 1
    exact (Equiv.sum_comp e.symm (fun i => hH.eigenvalues i * Real.log (hH.eigenvalues i) / Real.log 2)).symm

lemma c71_block_unitary_diag_sum {β : Type*} [Fintype β] [DecidableEq β]
    (P : β → Prop) [DecidablePred P]
    (K W : Matrix β β ℂ) (lam : β → ℝ)
    (U' : Matrix {b : β // P b} {b : β // P b} ℂ) (lam' : {b : β // P b} → ℝ)
    (hW1 : W.conjTranspose * W = 1) (hW2 : W * W.conjTranspose = 1)
    (hKW : K = W * Matrix.diagonal (fun b => (lam b : ℂ)) * W.conjTranspose)
    (hU1 : U'.conjTranspose * U' = 1) (hU2 : U' * U'.conjTranspose = 1)
    (hKU : ∀ i j : {b : β // P b},
      K i.1 j.1 = (U' * Matrix.diagonal (fun b => (lam' b : ℂ)) * U'.conjTranspose) i j)
    (hzero : ∀ i j : β, ¬ P i ∨ ¬ P j → K i j = 0)
    (g : ℝ → ℝ) (hg0 : g 0 = 0) :
    ∑ b : β, g (lam b) = ∑ b' : {b : β // P b}, g (lam' b') := by
  have hsumC : ∀ (f : β → ℂ), (∀ k, ¬ P k → f k = 0) →
      ∑ k : β, f k = ∑ k' : {b : β // P b}, f k'.1 := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter P))]
    · rw [← Finset.sum_subtype (Finset.univ.filter P)
        (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f]
    · intro k _ hk
      exact hf k (fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
  let Q : Matrix β β ℂ := fun i j =>
    if hi : P i then (if hj : P j then U' ⟨i, hi⟩ ⟨j, hj⟩ else 0)
    else (if i = j then 1 else 0)
  have hQ : ∀ i j, Q i j = if hi : P i then (if hj : P j then U' ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else (if i = j then 1 else 0) := fun _ _ => rfl
  have hQct : ∀ i j, Q.conjTranspose i j = star (Q j i) := fun _ _ => rfl
  let d₂ : β → ℝ := fun j => if hj : P j then lam' ⟨j, hj⟩ else 0
  have hd₂ : ∀ j, d₂ j = if hj : P j then lam' ⟨j, hj⟩ else 0 := fun _ => rfl
  have hQ1 : Q.conjTranspose * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : P i <;> by_cases hj : P j
    · rw [hsumC (fun k => Q.conjTranspose i k * Q k j) (fun k hk => by
        have hki : k ≠ i := fun h => hk (h ▸ hi)
        simp only [hQct, hQ, hk, hki, ↓reduceDIte, ↓reduceIte, star_zero, zero_mul])]
      have hcongr : ∑ k' : {b : β // P b}, Q.conjTranspose i k'.1 * Q k'.1 j =
          ∑ k' : {b : β // P b}, U'.conjTranspose ⟨i, hi⟩ k' * U' k' ⟨j, hj⟩ :=
        Finset.sum_congr rfl fun k' _ => by
          rcases k' with ⟨k, hk⟩
          simp only [hQct, hQ, Matrix.conjTranspose_apply, hk, hi, hj, ↓reduceDIte]
      rw [hcongr, ← Matrix.mul_apply, hU1, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
      · have hne : (⟨i, hi⟩ : {b : β // P b}) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
        simp only [hij, hne, ↓reduceIte]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : P k
      · simp only [hQ, hk, hj, ↓reduceDIte, mul_zero]
      · have hki : k ≠ i := fun h => hk (h ▸ hi)
        simp only [hQct, hQ, hk, hki, ↓reduceDIte, ↓reduceIte, star_zero, zero_mul]
    · have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : P k
      · simp only [hQct, hQ, hk, hi, ↓reduceDIte, star_zero, zero_mul]
      · have hkj : k ≠ j := fun h => hk (h ▸ hj)
        simp only [hQ, hk, hkj, ↓reduceDIte, ↓reduceIte, mul_zero]
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp only [hQct, hQ, hi, ↓reduceDIte, ↓reduceIte, star_one, one_mul]
        · simp only [hQct, hQ, hi, hij, ↓reduceDIte, ↓reduceIte, mul_zero]
      · intro k _ hki
        by_cases hk : P k
        · simp only [hQct, hQ, hk, hi, ↓reduceDIte, star_zero, zero_mul]
        · simp only [hQct, hQ, hk, hki, ↓reduceDIte, ↓reduceIte, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hQ2 : Q * Q.conjTranspose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : P i <;> by_cases hj : P j
    · rw [hsumC (fun k => Q i k * Q.conjTranspose k j) (fun k hk => by
        simp only [hQ, hi, hk, ↓reduceDIte, zero_mul])]
      have hcongr : ∑ k' : {b : β // P b}, Q i k'.1 * Q.conjTranspose k'.1 j =
          ∑ k' : {b : β // P b}, U' ⟨i, hi⟩ k' * U'.conjTranspose k' ⟨j, hj⟩ :=
        Finset.sum_congr rfl fun k' _ => by
          rcases k' with ⟨k, hk⟩
          simp only [hQct, hQ, Matrix.conjTranspose_apply, hk, hi, hj, ↓reduceDIte]
      rw [hcongr, ← Matrix.mul_apply, hU2, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
      · have hne : (⟨i, hi⟩ : {b : β // P b}) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
        simp only [hij, hne, ↓reduceIte]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : P k
      · have hjk : j ≠ k := fun h => hj (h ▸ hk)
        simp only [hQct, hQ, hj, hjk, ↓reduceDIte, ↓reduceIte, star_zero, mul_zero]
      · simp only [hQ, hi, hk, ↓reduceDIte, zero_mul]
    · have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : P k
      · have hik : i ≠ k := fun h => hi (h ▸ hk)
        simp only [hQ, hi, hik, ↓reduceDIte, ↓reduceIte, zero_mul]
      · simp only [hQct, hQ, hj, hk, ↓reduceDIte, star_zero, mul_zero]
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp only [hQct, hQ, hi, ↓reduceDIte, ↓reduceIte, star_one, mul_one]
        · have hji : j ≠ i := Ne.symm hij
          simp only [hQct, hQ, hi, hj, hji, hij, ↓reduceDIte, ↓reduceIte, star_zero, mul_zero]
      · intro k _ hki
        have hik : i ≠ k := Ne.symm hki
        simp only [hQ, hi, hik, ↓reduceDIte, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hKQ : K = Q * Matrix.diagonal (fun b => (d₂ b : ℂ)) * Q.conjTranspose := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    by_cases hi : P i
    · by_cases hj : P j
      · rw [hKU ⟨i, hi⟩ ⟨j, hj⟩, Matrix.mul_apply]
        simp only [Matrix.mul_diagonal]
        rw [hsumC (fun k => Q i k * (d₂ k : ℂ) * Q.conjTranspose k j) (fun k hk => by
          simp only [hQ, hi, hk, ↓reduceDIte, zero_mul])]
        exact Finset.sum_congr rfl fun k' _ => by
          rcases k' with ⟨k, hk⟩
          simp only [hQct, hQ, hd₂, Matrix.conjTranspose_apply, hi, hj, hk, ↓reduceDIte]
      · rw [hzero i j (Or.inr hj)]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : P k
        · have hjk : j ≠ k := fun h => hj (h ▸ hk)
          simp only [hQct, hQ, hj, hjk, ↓reduceDIte, ↓reduceIte, star_zero, mul_zero]
        · simp only [hQ, hi, hk, ↓reduceDIte, zero_mul]
    · rw [hzero i j (Or.inl hi)]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : P k
      · have hik : i ≠ k := fun h => hi (h ▸ hk)
        simp only [hQ, hi, hik, ↓reduceDIte, ↓reduceIte, zero_mul]
      · simp only [hd₂, hk, ↓reduceDIte, Complex.ofReal_zero, mul_zero, zero_mul]
  rw [c70_unitary_diag_sum_eq K W Q lam d₂ hW1 hW2 hQ1 hQ2 hKW hKQ g]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter P))]
  · have hsub : ∑ x ∈ Finset.univ.filter P, g (d₂ x) = ∑ k' : {b : β // P b}, g (d₂ k'.1) :=
      Finset.sum_subtype (Finset.univ.filter P)
        (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun b => g (d₂ b))
    rw [hsub]
    exact Finset.sum_congr rfl fun k' _ => by
      rcases k' with ⟨k, hk⟩
      simp only [hd₂, hk, ↓reduceDIte]
  · intro k _ hk
    have hPk : ¬ P k := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    simp only [hd₂, hPk, ↓reduceDIte, hg0]

lemma c71_card_pairStep {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {n : ℕ} (f : α → Fin (n + 2)) (g : β → Fin 3)
    (hg1 : (Finset.univ.filter (fun b => g b = 1)).card = 2)
    (hg2 : (Finset.univ.filter (fun b => g b = 2)).card = 1)
    (hf : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun a => f a = k.succ)).card = Nat.choose n k.1 * 2 ^ (n - k.1)) :
    ∀ k : Fin (n + 2),
      (Finset.univ.filter (fun p : α × β => c67_pairStep f g p = k.succ)).card =
        Nat.choose (n + 1) k.1 * 2 ^ (n + 1 - k.1) := by
  intro k
  by_cases hk0 : k.1 = 0
  · have hset : Finset.univ.filter (fun p : α × β => c67_pairStep f g p = k.succ) =
        (Finset.univ.filter (fun a : α => f a = (⟨0, by omega⟩ : Fin (n + 1)).succ)) ×ˢ
        (Finset.univ.filter (fun b : β => g b = 1)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      dsimp only [c67_pairStep]
      constructor
      · intro h
        by_cases h0 : (f a).1 = 0
        · simp only [eq_true h0, ↓reduceIte] at h
          exact absurd (congrArg Fin.val h) (by simp only [Fin.val_zero, Fin.val_succ]; omega)
        · simp only [eq_false h0, ↓reduceIte] at h
          by_cases hg2' : g b = 2
          · simp only [eq_true hg2', ↓reduceIte] at h
            exact absurd (congrArg Fin.val h) (by simp only [Fin.val_succ]; omega)
          · simp only [eq_false hg2', ↓reduceIte] at h
            by_cases hg1' : g b = 1
            · simp only [eq_true hg1', ↓reduceIte] at h
              refine ⟨Fin.ext ?_, hg1'⟩
              have hv := congrArg Fin.val h
              simp only [Fin.val_castSucc, Fin.val_succ] at hv ⊢; omega
            · simp only [eq_false hg1', ↓reduceIte] at h
              exact absurd (congrArg Fin.val h) (by simp only [Fin.val_zero, Fin.val_succ]; omega)
      · rintro ⟨ha, hb⟩
        have h0 : (f a).1 ≠ 0 := by rw [ha]; simp only [Fin.val_succ]; omega
        have h2 : g b ≠ 2 := by rw [hb]; decide
        simp only [eq_false h0, eq_false h2, eq_true hb, ↓reduceIte]
        apply Fin.ext; rw [ha]; simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [hset, Finset.card_product, hf ⟨0, by omega⟩, hg1, hk0]
    simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, pow_succ]
  · by_cases hkn : k.1 = n + 1
    · have hset : Finset.univ.filter (fun p : α × β => c67_pairStep f g p = k.succ) =
          (Finset.univ.filter (fun a : α => f a = (⟨n, by omega⟩ : Fin (n + 1)).succ)) ×ˢ
          (Finset.univ.filter (fun b : β => g b = 2)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
        dsimp only [c67_pairStep]
        constructor
        · intro h
          by_cases h0 : (f a).1 = 0
          · simp only [eq_true h0, ↓reduceIte] at h
            exact absurd (congrArg Fin.val h) (by simp only [Fin.val_zero, Fin.val_succ]; omega)
          · simp only [eq_false h0, ↓reduceIte] at h
            by_cases hg2' : g b = 2
            · simp only [eq_true hg2', ↓reduceIte] at h
              refine ⟨Fin.ext ?_, hg2'⟩
              have hv := congrArg Fin.val h
              simp only [Fin.val_succ] at hv ⊢; omega
            · simp only [eq_false hg2', ↓reduceIte] at h
              by_cases hg1' : g b = 1
              · simp only [eq_true hg1', ↓reduceIte] at h
                have hv := congrArg Fin.val h
                have hlt := (f a).isLt
                simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
              · simp only [eq_false hg1', ↓reduceIte] at h
                exact absurd (congrArg Fin.val h) (by simp only [Fin.val_zero, Fin.val_succ]; omega)
        · rintro ⟨ha, hb⟩
          have h0 : (f a).1 ≠ 0 := by rw [ha]; simp only [Fin.val_succ]; omega
          simp only [eq_false h0, eq_true hb, ↓reduceIte]
          apply Fin.ext; rw [ha]; simp only [Fin.val_succ]; omega
      rw [hset, Finset.card_product, hf ⟨n, by omega⟩, hg2, hkn]
      simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one]
    · have hklt : k.1 < n + 1 := by omega
      have hkp : 1 ≤ k.1 := by omega
      let j : ℕ := k.1 - 1
      have hjk : k.1 = j + 1 := by omega
      let S1 := (Finset.univ.filter (fun a : α => f a = (⟨j + 1, by omega⟩ : Fin (n + 1)).succ)) ×ˢ
        (Finset.univ.filter (fun b : β => g b = 1))
      let S2 := (Finset.univ.filter (fun a : α => f a = (⟨j, by omega⟩ : Fin (n + 1)).succ)) ×ˢ
        (Finset.univ.filter (fun b : β => g b = 2))
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [S1, S2, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1.2] at h2
        exact absurd h2.2 (by decide)
      have hset : Finset.univ.filter (fun p : α × β => c67_pairStep f g p = k.succ) = S1 ∪ S2 := by
        ext ⟨a, b⟩
        simp only [S1, S2, Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [c67_pairStep]
        constructor
        · intro h
          by_cases h0 : (f a).1 = 0
          · simp only [eq_true h0, ↓reduceIte] at h
            exact absurd (congrArg Fin.val h) (by simp only [Fin.val_zero, Fin.val_succ]; omega)
          · simp only [eq_false h0, ↓reduceIte] at h
            by_cases hg2' : g b = 2
            · simp only [eq_true hg2', ↓reduceIte] at h
              right; refine ⟨Fin.ext ?_, hg2'⟩
              have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv ⊢; omega
            · simp only [eq_false hg2', ↓reduceIte] at h
              by_cases hg1' : g b = 1
              · simp only [eq_true hg1', ↓reduceIte] at h
                left; refine ⟨Fin.ext ?_, hg1'⟩
                have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at hv ⊢; omega
              · simp only [eq_false hg1', ↓reduceIte] at h
                exact absurd (congrArg Fin.val h) (by simp only [Fin.val_zero, Fin.val_succ]; omega)
        · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
          · have h0 : (f a).1 ≠ 0 := by rw [ha]; simp only [Fin.val_succ]; omega
            have h2 : g b ≠ 2 := by rw [hb]; decide
            simp only [eq_false h0, eq_false h2, eq_true hb, ↓reduceIte]
            apply Fin.ext; rw [ha]; simp only [Fin.val_castSucc, Fin.val_succ]; omega
          · have h0 : (f a).1 ≠ 0 := by rw [ha]; simp only [Fin.val_succ]; omega
            simp only [eq_false h0, eq_true hb, ↓reduceIte]
            apply Fin.ext; rw [ha]; simp only [Fin.val_succ]; omega
      rw [hset, Finset.card_union_of_disjoint hdisj]
      dsimp only [S1, S2]
      rw [Finset.card_product, Finset.card_product, hf ⟨j + 1, by omega⟩, hf ⟨j, by omega⟩, hg1, hg2]
      have hsub : n - j = (n - (j + 1)) + 1 := by omega
      have hsub2 : n + 1 - (j + 1) = n - j := by omega
      rw [hjk, hsub2, hsub, Nat.choose_succ_succ, pow_succ]
      ring

lemma c71_w23_card : ∀ (n : ℕ) (k : Fin (n + 1)),
    (Finset.univ.filter (fun p : Fin (powDim4 c67_dE n 2) × Fin (powDim4 c67_dE n 3) =>
      c67_w23 n p = k.succ)).card = Nat.choose n k.1 * 2 ^ (n - k.1)
  | 0, k => by
      have hk : k = 0 := Fin.ext (by omega)
      subst hk
      decide
  | n + 1, k => by
      let e := (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
        (Equiv.prodProdProdComm (Fin (powDim4 c67_dE n 2)) (Fin (c67_dE 2))
          (Fin (powDim4 c67_dE n 3)) (Fin (c67_dE 3)))
      have h1 : (Finset.univ.filter (fun p : Fin (powDim4 c67_dE (n + 1) 2) × Fin (powDim4 c67_dE (n + 1) 3) =>
          c67_w23 (n + 1) p = k.succ)).card =
        (Finset.univ.filter (fun q : (Fin (powDim4 c67_dE n 2) × Fin (powDim4 c67_dE n 3)) ×
            (Fin (c67_dE 2) × Fin (c67_dE 3)) =>
          c67_pairStep (c67_w23 n) c67_g23 q = k.succ)).card :=
        c67_card_filter_equiv e (fun q => c67_pairStep (c67_w23 n) c67_g23 q = k.succ)
      rw [h1]
      exact c71_card_pairStep (c67_w23 n) c67_g23 (by decide) (by decide) (c71_w23_card n) k

lemma c71_w03_card : ∀ (n : ℕ) (k : Fin (n + 1)),
    (Finset.univ.filter (fun p : Fin (powDim4 c67_dE n 0) × Fin (powDim4 c67_dE n 3) =>
      c67_w03 n p = k.succ)).card = Nat.choose n k.1 * 2 ^ (n - k.1)
  | 0, k => by
      have hk : k = 0 := Fin.ext (by omega)
      subst hk
      decide
  | n + 1, k => by
      let e := (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
        (Equiv.prodProdProdComm (Fin (powDim4 c67_dE n 0)) (Fin (c67_dE 0))
          (Fin (powDim4 c67_dE n 3)) (Fin (c67_dE 3)))
      have h1 : (Finset.univ.filter (fun p : Fin (powDim4 c67_dE (n + 1) 0) × Fin (powDim4 c67_dE (n + 1) 3) =>
          c67_w03 (n + 1) p = k.succ)).card =
        (Finset.univ.filter (fun q : (Fin (powDim4 c67_dE n 0) × Fin (powDim4 c67_dE n 3)) ×
            (Fin (c67_dE 0) × Fin (c67_dE 3)) =>
          c67_pairStep (c67_w03 n) c67_g03 q = k.succ)).card :=
        c67_card_filter_equiv e (fun q => c67_pairStep (c67_w03 n) c67_g03 q = k.succ)
      rw [h1]
      exact c71_card_pairStep (c67_w03 n) c67_g03 (by decide) (by decide) (c71_w03_card n) k

lemma c71_coupled_flag_and_rank_bound {α β γ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    (n : ℕ) (T : γ → Matrix α β ℂ)
    (KA : Matrix α α ℂ) (KB : Matrix β β ℂ)
    (hKA : IsUnit KA.det) (hKB : IsUnit KB.det)
    (wA : α → Fin (n + 1)) (wB : β → Fin (n + 2))
    (hcardA : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun a => wA a = k)).card ≤ Nat.choose n k.1 * 2 ^ (n - k.1))
    (hcardB : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun b => wB b = k.succ)).card ≤ Nat.choose n k.1 * 2 ^ (n - k.1))
    (hsupp0 : ∀ c a b, wB b = 0 → T c a b = 0)
    (hsupp : ∀ c a b, (wA a).1 + ((wB b).1 - 1) < n → T c a b = 0)
    (UA : Matrix α α ℂ) (lamA : α → ℝ)
    (UB : Matrix β β ℂ) (lamB : β → ℝ)
    (hUA1 : UA.conjTranspose * UA = 1) (hUA2 : UA * UA.conjTranspose = 1)
    (hUB1 : UB.conjTranspose * UB = 1) (hUB2 : UB * UB.conjTranspose = 1)
    (hHA : ∑ c : γ, (KA * T c * KB.transpose) * (KA * T c * KB.transpose).conjTranspose =
      UA * Matrix.diagonal (fun i => (lamA i : ℂ)) * UA.conjTranspose)
    (hHB : ∑ c : γ, (KA * T c * KB.transpose).transpose *
        (KA * T c * KB.transpose).transpose.conjTranspose =
      UB * Matrix.diagonal (fun j => (lamB j : ℂ)) * UB.conjTranspose)
    (hnorm : ∑ c : γ, ∑ a : α, ∑ b : β, Complex.normSq ((KA * T c * KB.transpose) a b) = 1) :
    ((- ∑ i : α, lamA i * Real.log (lamA i) / Real.log 2) +
     (- ∑ j : β, lamB j * Real.log (lamB j) / Real.log 2) ≤
      3 * (n : ℝ) + 2 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2)) ∧
    (- ∑ j : β, lamB j * Real.log (lamB j) / Real.log 2 ≤
      (n : ℝ) * (Real.log 3 / Real.log 2)) := by
  obtain ⟨VA, blkA, hVA1, hVA2, hblkA_card, hVA_vanish⟩ :=
    c64_flag_unitary_exists n wA KA hKA
  obtain ⟨VB, blkB, hVB1, hVB2, hblkB_card, hVB_vanish⟩ :=
    c64_flag_unitary_exists (n + 1) wB KB hKB
  let M : γ → Matrix α β ℂ := fun c => KA * T c * KB.transpose
  let P : γ → Matrix α β ℂ := fun c => M c * VB.conjTranspose.transpose
  let β' := {b : β // blkB b ≠ 0}
  let P_sub : γ → Matrix α β' ℂ := fun c a b' => P c a b'.1
  have hP_eq : ∀ c, P c = (KA * T c) * (VB.conjTranspose * KB).transpose := fun c => by
    dsimp only [P, M]
    rw [Matrix.mul_assoc, ← Matrix.transpose_mul]
  have hP_zero : ∀ c a b, blkB b = 0 → P c a b = 0 := by
    intro c a b hb0
    rw [hP_eq c, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx0 : wB x = 0
    · have h0 : (KA * T c) a x = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun y _ => by rw [hsupp0 c y x hx0, mul_zero]
      rw [h0, zero_mul]
    · have hlt : (blkB b).1 < (wB x).1 := by
        have hxne : (wB x).1 ≠ 0 := fun h => hx0 (Fin.ext h)
        rw [hb0]; simp only [Fin.val_zero]; omega
      rw [Matrix.transpose_apply, hVB_vanish b x hlt, mul_zero]
  have hVB_tt : VB.conjTranspose.transpose * VB.conjTranspose.transpose.conjTranspose = 1 := by
    have hct : VB.conjTranspose.transpose.conjTranspose = VB.transpose := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_star]
    rw [hct, ← Matrix.transpose_mul, hVB2, Matrix.transpose_one]
  have hP_gramA : ∀ c, P c * (P c).conjTranspose = M c * (M c).conjTranspose := fun c => by
    dsimp only [P]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (M c),
      ← Matrix.mul_assoc VB.conjTranspose.transpose, hVB_tt, Matrix.one_mul]
  have hsumB : ∀ (f : β → ℂ), (∀ b, blkB b = 0 → f b = 0) →
      ∑ b : β, f b = ∑ b' : β', f b'.1 := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun b => blkB b ≠ 0)))]
    · rw [← Finset.sum_subtype (Finset.univ.filter (fun b => blkB b ≠ 0))
        (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f]
    · intro b _ hb
      have h0 : blkB b = 0 := by
        by_contra hne
        exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne⟩)
      exact hf b h0
  have hP_sub_gramA_c : ∀ c, P_sub c * (P_sub c).conjTranspose = P c * (P c).conjTranspose := fun c => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P_sub]
    exact (hsumB (fun b => P c i b * star (P c j b))
      (fun b hb => by rw [hP_zero c i b hb, zero_mul])).symm
  have hP_sub_gramA : ∑ c : γ, P_sub c * (P_sub c).conjTranspose =
      UA * Matrix.diagonal (fun i => (lamA i : ℂ)) * UA.conjTranspose := by
    rw [← hHA]
    exact Finset.sum_congr rfl fun c _ => by rw [hP_sub_gramA_c c, hP_gramA c]
  let K : Matrix β β ℂ := ∑ c : γ, (P c).transpose * (P c).transpose.conjTranspose
  let K_sub : Matrix β' β' ℂ := ∑ c : γ, (P_sub c).transpose * (P_sub c).transpose.conjTranspose
  have hK_sub_herm : K_sub.IsHermitian := by
    ext i j
    simp only [K_sub, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hspec_sub := c68_herm_spectral_eq hK_sub_herm
  let U' : Matrix β' β' ℂ := hK_sub_herm.eigenvectorUnitary.1
  let lam' : β' → ℝ := hK_sub_herm.eigenvalues
  have hU'1 : U'.conjTranspose * U' = 1 := hspec_sub.2.1
  have hU'2 : U' * U'.conjTranspose = 1 := hspec_sub.1
  have hK_sub_eq : K_sub = U' * Matrix.diagonal (fun j => (lam' j : ℂ)) * U'.conjTranspose :=
    hspec_sub.2.2
  let W : Matrix β β ℂ := VB.conjTranspose * UB
  have hW1 : W.conjTranspose * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc VB, hVB2, Matrix.one_mul, hUB1]
  have hW2 : W * W.conjTranspose = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc UB, hUB2, Matrix.one_mul, hVB1]
  have hKW : K = W * Matrix.diagonal (fun b => (lamB b : ℂ)) * W.conjTranspose := by
    have hK_eq : K = VB.conjTranspose *
        (∑ c : γ, (M c).transpose * (M c).transpose.conjTranspose) * VB := by
      dsimp only [K]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [P]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hK_eq, hHB]
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hKU : ∀ i j : β',
      K i.1 j.1 = (U' * Matrix.diagonal (fun b' => (lam' b' : ℂ)) * U'.conjTranspose) i j := by
    intro i j
    rw [← hK_sub_eq]
    simp only [K, K_sub, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply]
    rfl
  have hK_zero : ∀ i j : β, ¬ (blkB i ≠ 0) ∨ ¬ (blkB j ≠ 0) → K i j = 0 := by
    intro i j hij
    simp only [K, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ => ?_
    rcases hij with hi | hj
    · have hi0 : blkB i = 0 := by by_contra h; exact hi h
      rw [hP_zero c a i hi0, zero_mul]
    · have hj0 : blkB j = 0 := by by_contra h; exact hj h
      rw [hP_zero c a j hj0, star_zero, mul_zero]
  have hentB : - ∑ j : β, lamB j * Real.log (lamB j) / Real.log 2 =
      - ∑ b' : β', lam' b' * Real.log (lam' b') / Real.log 2 := by
    congr 1
    exact c71_block_unitary_diag_sum (fun b => blkB b ≠ 0) K W lamB U' lam'
      hW1 hW2 hKW hU'1 hU'2 hKU hK_zero (fun x => x * Real.log x / Real.log 2)
      (by simp only [zero_mul, zero_div])
  have hre_mul_star : ∀ z : ℂ, (z * star z).re = Complex.normSq z := fun z => by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  have hnorm_sub : ∑ c : γ, ∑ a : α, ∑ b' : β', Complex.normSq (P_sub c a b') = 1 := by
    rw [← hnorm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    have hdiag : (P_sub c * (P_sub c).conjTranspose) a a = (M c * (M c).conjTranspose) a a := by
      rw [hP_sub_gramA_c c, hP_gramA c]
    have hre := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, hre_mul_star] at hre
    exact hre
  let blkB_sub : β' → Fin (n + 1) := fun b' => ⟨(blkB b'.1).1 - 1, by omega⟩
  have hcardB_sub : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun b' : β' => blkB_sub b' = k)).card ≤
        Nat.choose n k.1 * 2 ^ (n - k.1) := by
    intro k
    have hinj : (Finset.univ.filter (fun b' : β' => blkB_sub b' = k)).card ≤
        (Finset.univ.filter (fun b : β => blkB b = k.succ)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro b' hb'
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
        have hpos : 0 < (blkB b'.1).1 := Nat.pos_of_ne_zero (fun h => b'.2 (Fin.ext h))
        have hv := congrArg Fin.val hb'
        dsimp only [blkB_sub] at hv
        exact Fin.ext (by simp only [Fin.val_succ]; omega)
      · intro x _ y _ hxy
        exact Subtype.ext hxy
    exact le_trans hinj (le_trans (hblkB_card k.succ) (hcardB k))
  have hsupp_sub : ∀ c a (b' : β'), (blkA a).1 + (blkB_sub b').1 < n →
      (VA.conjTranspose * P_sub c * (1 : Matrix β' β' ℂ).conjTranspose.transpose) a b' = 0 := by
    intro c a b' hlt
    rw [Matrix.conjTranspose_one, Matrix.transpose_one, Matrix.mul_one]
    have heq : (VA.conjTranspose * P_sub c) a b' =
        (VA.conjTranspose * (KA * T c * KB.transpose) * VB.conjTranspose.transpose) a b'.1 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    rw [heq]
    let wB' : β → Fin (n + 1) := fun b => ⟨(wB b).1 - 1, by omega⟩
    let blkB' : β → Fin (n + 1) := fun b => ⟨(blkB b).1 - 1, by omega⟩
    exact c69_double_flag_vanish_ge n VA KA VB KB (T c) wA blkA wB' blkB'
      hVA_vanish (fun y x h => hVB_vanish y x (by dsimp only [blkB', wB'] at h; omega))
      (hsupp c) a b'.1 hlt
  have hcoupled : (- ∑ i : α, lamA i * Real.log (lamA i) / Real.log 2) +
      (- ∑ j : β, lamB j * Real.log (lamB j) / Real.log 2) ≤
      3 * (n : ℝ) + 2 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) := by
    rw [hentB]
    exact c69_tripartite_double_gram_spectral_le_of_supp_ge n P_sub UA VA U' 1 lamA lam'
      blkA blkB_sub hUA1 hUA2 hU'1 hU'2 hVA1 hVA2
      (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
      (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
      hP_sub_gramA hK_sub_eq hnorm_sub hsupp_sub
      (fun k => le_trans (hblkA_card k) (hcardA k)) hcardB_sub
  have hlam'_nonneg : ∀ b' : β', 0 ≤ lam' b' := by
    intro b'
    have hdiag : U'.conjTranspose * K_sub * U' = Matrix.diagonal (fun j => (lam' j : ℂ)) := by
      calc U'.conjTranspose * K_sub * U'
          = U'.conjTranspose * (U' * Matrix.diagonal (fun j => (lam' j : ℂ)) * U'.conjTranspose) * U' := by
              rw [hK_sub_eq]
        _ = (U'.conjTranspose * U') * Matrix.diagonal (fun j => (lam' j : ℂ)) * (U'.conjTranspose * U') := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => (lam' j : ℂ)) := by
              rw [hU'1, Matrix.one_mul, Matrix.mul_one]
    have hent : (lam' b' : ℂ) = (U'.conjTranspose * K_sub * U') b' b' := by
      rw [hdiag, Matrix.diagonal_apply_eq]
    have hK_mul : U'.conjTranspose * K_sub * U' =
        ∑ c : γ, (U'.conjTranspose * (P_sub c).transpose) *
          (U'.conjTranspose * (P_sub c).transpose).conjTranspose := by
      dsimp only [K_sub]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hK_mul] at hent
    have hre := congrArg Complex.re hent
    simp only [Complex.ofReal_re, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, hre_mul_star] at hre
    rw [hre]
    exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _
  have hlam'_sum : ∑ b' : β', lam' b' = 1 := by
    have htr1 : Matrix.trace K_sub = ∑ b' : β', (lam' b' : ℂ) := by
      calc Matrix.trace K_sub
          = Matrix.trace (U' * Matrix.diagonal (fun j => (lam' j : ℂ)) * U'.conjTranspose) := by
              rw [hK_sub_eq]
        _ = Matrix.trace (U'.conjTranspose * (U' * Matrix.diagonal (fun j => (lam' j : ℂ)))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((U'.conjTranspose * U') * Matrix.diagonal (fun j => (lam' j : ℂ))) := by
              rw [← Matrix.mul_assoc]
        _ = Matrix.trace (Matrix.diagonal (fun j => (lam' j : ℂ))) := by
              rw [hU'1, Matrix.one_mul]
        _ = ∑ b' : β', (lam' b' : ℂ) := Matrix.trace_diagonal _
    have htr2 : (Matrix.trace K_sub).re = 1 := by
      have htr_def : Matrix.trace K_sub =
          ∑ b' : β', ∑ c : γ, ∑ a : α, P_sub c a b' * star (P_sub c a b') := by
        simp only [Matrix.trace, Matrix.diag, K_sub, Matrix.sum_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.conjTranspose_apply]
      rw [htr_def]
      simp only [Complex.re_sum, hre_mul_star]
      rw [Finset.sum_comm]
      have hswap : ∀ c : γ, ∑ b' : β', ∑ a : α, Complex.normSq (P_sub c a b') =
          ∑ a : α, ∑ b' : β', Complex.normSq (P_sub c a b') := fun _ => Finset.sum_comm
      simp_rw [hswap]
      exact hnorm_sub
    have hre := congrArg Complex.re htr1
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    linarith
  have hcard_sub : Fintype.card β' ≤ 3 ^ n := by
    calc Fintype.card β'
        = (Finset.univ : Finset β').card := rfl
      _ = ∑ k : Fin (n + 1), (Finset.univ.filter (fun b' : β' => blkB_sub b' = k)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext b'
              simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
              exact ⟨blkB_sub b', rfl⟩
            · intro k₁ _ k₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro b' h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact hne (h1.symm.trans h2)
      _ ≤ ∑ k : Fin (n + 1), Nat.choose n k.1 * 2 ^ (n - k.1) :=
            Finset.sum_le_sum fun k _ => hcardB_sub k
      _ = 3 ^ n := c70_sum_choose_mul_two_pow_sub n
  have hcard_pos : 0 < Fintype.card β' := by
    by_contra h0
    have h0' : Fintype.card β' = 0 := by omega
    have hemp : IsEmpty β' := Fintype.card_eq_zero_iff.mp h0'
    rw [Finset.univ_eq_empty_iff.mpr hemp, Finset.sum_empty] at hlam'_sum
    linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hrank : - ∑ j : β, lamB j * Real.log (lamB j) / Real.log 2 ≤
      (n : ℝ) * (Real.log 3 / Real.log 2) := by
    rw [hentB]
    calc - ∑ b' : β', lam' b' * Real.log (lam' b') / Real.log 2
        ≤ Real.log (Fintype.card β' : ℝ) / Real.log 2 :=
            c71_shannon_le_log_card lam' hlam'_nonneg hlam'_sum
      _ ≤ Real.log ((3 ^ n : ℕ) : ℝ) / Real.log 2 := by
            refine div_le_div_of_nonneg_right ?_ hlog2.le
            exact Real.log_le_log (by positivity) (by exact_mod_cast hcard_sub)
      _ = (n : ℝ) * (Real.log 3 / Real.log 2) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_assoc]
  exact ⟨hcoupled, hrank⟩

lemma c71_cutEntropy_coupled_and_rank_bound {d : Fin 4 → ℕ} (F : Tensor 4 d)
    (L₁ L₂ : Finset (Fin 4)) {α β γ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    (eA : ((s : L₁) → Fin (d s.1)) ≃ α)
    (eB : ((s : (L₂ᶜ : Finset (Fin 4))) → Fin (d s.1)) ≃ β)
    (n : ℕ) (T : γ → Matrix α β ℂ)
    (KA : Matrix α α ℂ) (KB : Matrix β β ℂ)
    (hKA : IsUnit KA.det) (hKB : IsUnit KB.det)
    (wA : α → Fin (n + 1)) (wB : β → Fin (n + 2))
    (hcardA : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun a => wA a = k)).card ≤ Nat.choose n k.1 * 2 ^ (n - k.1))
    (hcardB : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun b => wB b = k.succ)).card ≤ Nat.choose n k.1 * 2 ^ (n - k.1))
    (hsupp0 : ∀ c a b, wB b = 0 → T c a b = 0)
    (hsupp : ∀ c a b, (wA a).1 + ((wB b).1 - 1) < n → T c a b = 0)
    (hRA : Matrix.reindex eA eA (reducedDensityMatrix F L₁) =
      ∑ c : γ, (KA * T c * KB.transpose) * (KA * T c * KB.transpose).conjTranspose)
    (hRB : Matrix.reindex eB eB (reducedDensityMatrix F L₂ᶜ) =
      ∑ c : γ, (KA * T c * KB.transpose).transpose *
        (KA * T c * KB.transpose).transpose.conjTranspose)
    (hnorm : ∑ c : γ, ∑ a : α, ∑ b : β, Complex.normSq ((KA * T c * KB.transpose) a b) = 1) :
    (cutEntropy F L₁ + cutEntropy F L₂ ≤
      3 * (n : ℝ) + 2 * (Real.log ((n : ℝ) + 1) / Real.log 2)) ∧
    (cutEntropy F L₂ ≤ (n : ℝ) * (Real.log 3 / Real.log 2)) := by
  obtain ⟨UA, lamA, hUA1, hUA2, hspecA, hentA⟩ := c71_reindex_spectral F L₁ eA
  obtain ⟨UB, lamB, hUB1, hUB2, hspecB, hentB⟩ := c71_reindex_spectral F L₂ᶜ eB
  rw [hRA] at hspecA
  rw [hRB] at hspecB
  have hmain := c71_coupled_flag_and_rank_bound n T KA KB hKA hKB wA wB
    hcardA hcardB hsupp0 hsupp UA lamA UB lamB hUA1 hUA2 hUB1 hUB2 hspecA hspecB hnorm
  rw [← hentA, ← hentB, c69_cutEntropy_compl_eq F L₂, Nat.cast_add, Nat.cast_one] at hmain
  exact hmain

lemma c71_crofton_lincomb_le (n : ℕ) (S0 S1 S2 S3 S01 S12 : ℝ)
    (h0 : S0 + S01 ≤ 3 * (n : ℝ) + 2 * (Real.log ((n : ℝ) + 1) / Real.log 2))
    (h01 : S01 ≤ (n : ℝ) * (Real.log 3 / Real.log 2))
    (h2 : S2 + S12 ≤ 3 * (n : ℝ) + 2 * (Real.log ((n : ℝ) + 1) / Real.log 2))
    (h12 : S12 ≤ (n : ℝ) * (Real.log 3 / Real.log 2))
    (h1 : S1 ≤ 2 * (n : ℝ))
    (h3 : S3 ≤ (n : ℝ)) :
    (1 - Real.sqrt 2 / 2) * (S0 + S1 + S2 + S3) + (Real.sqrt 2 - 1) * (S01 + S12) ≤
      (n : ℝ) * (9 * (1 - Real.sqrt 2 / 2) +
        2 * (3 * Real.sqrt 2 / 2 - 2) * (Real.log 3 / Real.log 2)) +
      (4 * (1 - Real.sqrt 2 / 2)) * (Real.log ((n : ℝ) + 1) / Real.log 2) + 0 := by
  have hsq_lt : Real.sqrt 2 < 2 := by
    have h2 : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsq_gt : (4 : ℝ) / 3 < Real.sqrt 2 := by
    have h1' : Real.sqrt ((4 / 3 : ℝ) ^ 2) < Real.sqrt 2 :=
      Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    rw [Real.sqrt_sq (by norm_num)] at h1'
    exact h1'
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by linarith
  have hwd : 0 ≤ 3 * Real.sqrt 2 / 2 - 2 := by linarith
  calc (1 - Real.sqrt 2 / 2) * (S0 + S1 + S2 + S3) + (Real.sqrt 2 - 1) * (S01 + S12)
      = (1 - Real.sqrt 2 / 2) * (S0 + S01) + (1 - Real.sqrt 2 / 2) * (S2 + S12) +
        (1 - Real.sqrt 2 / 2) * S1 + (1 - Real.sqrt 2 / 2) * S3 +
        (3 * Real.sqrt 2 / 2 - 2) * (S01 + S12) := by ring
    _ ≤ (1 - Real.sqrt 2 / 2) * (3 * (n : ℝ) + 2 * (Real.log ((n : ℝ) + 1) / Real.log 2)) +
        (1 - Real.sqrt 2 / 2) * (3 * (n : ℝ) + 2 * (Real.log ((n : ℝ) + 1) / Real.log 2)) +
        (1 - Real.sqrt 2 / 2) * (2 * (n : ℝ)) + (1 - Real.sqrt 2 / 2) * (n : ℝ) +
        (3 * Real.sqrt 2 / 2 - 2) * ((n : ℝ) * (Real.log 3 / Real.log 2) +
          (n : ℝ) * (Real.log 3 / Real.log 2)) := by
          have ha := mul_le_mul_of_nonneg_left h0 hw1
          have hb := mul_le_mul_of_nonneg_left h2 hw1
          have hc := mul_le_mul_of_nonneg_left h1 hw1
          have hd := mul_le_mul_of_nonneg_left h3 hw1
          have he := mul_le_mul_of_nonneg_left (add_le_add h01 h12) hwd
          linarith
    _ = (n : ℝ) * (9 * (1 - Real.sqrt 2 / 2) +
          2 * (3 * Real.sqrt 2 / 2 - 2) * (Real.log 3 / Real.log 2)) +
        (4 * (1 - Real.sqrt 2 / 2)) * (Real.log ((n : ℝ) + 1) / Real.log 2) + 0 := by ring

lemma c71_regPrice_le_and_lt_naive_of_pow_crofton_bound {dim : Fin 4 → ℕ}
    (T : Tensor 4 dim) (hT : T ≠ 0)
    (hbound : ∀ (n : ℕ), 1 ≤ n →
      ∀ A, localInvertible A →
        squareCroftonEntropy (localFilterAct A (tensorPow4 T n)) ≤
          (n : ℝ) * (9 * (1 - Real.sqrt 2 / 2) +
            2 * (3 * Real.sqrt 2 / 2 - 2) * (Real.log 3 / Real.log 2)) +
          (4 * (1 - Real.sqrt 2 / 2)) * (Real.log ((n : ℝ) + 1) / Real.log 2) + 0) :
    qte_regSquareCroftonPrice T ≤
      9 * (1 - Real.sqrt 2 / 2) +
        2 * (3 * Real.sqrt 2 / 2 - 2) * (Real.log 3 / Real.log 2) ∧
    qte_regSquareCroftonPrice T <
      (1 - Real.sqrt 2 / 2) * (3 + 2 * (Real.log 3 / Real.log 2)) +
        2 * (Real.sqrt 2 - 1) * (Real.log 3 / Real.log 2) := by
  have hsq_lt : Real.sqrt 2 < 2 := by
    have h2 : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hle : qte_regSquareCroftonPrice T ≤
      9 * (1 - Real.sqrt 2 / 2) +
        2 * (3 * Real.sqrt 2 / 2 - 2) * (Real.log 3 / Real.log 2) :=
    c64_regPrice_le_of_log_const_bound T hT
      (9 * (1 - Real.sqrt 2 / 2) +
        2 * (3 * Real.sqrt 2 / 2 - 2) * (Real.log 3 / Real.log 2))
      (4 * (1 - Real.sqrt 2 / 2)) 0 (by linarith) le_rfl
      (fun n hn => c64_squareCroftonPrice_le_of_invertible (tensorPow4 T n) _ (hbound n hn))
  exact ⟨hle, lt_of_le_of_lt hle c65_E01_E12_bound_lt_naive⟩

def c72_e01c (d : Fin 4 → ℕ) :
    ((s : (({0, 1} : Finset (Fin 4))ᶜ : Finset (Fin 4))) → Fin (d s.1)) ≃ Fin (d 2) × Fin (d 3) where
  toFun x := (x ⟨2, by decide⟩, x ⟨3, by decide⟩)
  invFun p s :=
    match s with
    | ⟨2, _⟩ => p.1
    | ⟨3, _⟩ => p.2
    | ⟨0, h⟩ => absurd h (by decide)
    | ⟨1, h⟩ => absurd h (by decide)
  left_inv x := by
    funext ⟨s, hs⟩
    fin_cases s
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · rfl
    · rfl
  right_inv _ := rfl

def c72_e01cc (d : Fin 4 → ℕ) :
    ((s : { s : Fin 4 // s ∉ (({0, 1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) }) → Fin (d s.1)) ≃
      Fin (d 0) × Fin (d 1) where
  toFun x := (x ⟨0, by decide⟩, x ⟨1, by decide⟩)
  invFun p s :=
    match s with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
    | ⟨2, h⟩ => absurd h (by decide)
    | ⟨3, h⟩ => absurd h (by decide)
  left_inv x := by
    funext ⟨s, hs⟩
    fin_cases s
    · rfl
    · rfl
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
  right_inv _ := rfl

def c72_e12c (d : Fin 4 → ℕ) :
    ((s : (({1, 2} : Finset (Fin 4))ᶜ : Finset (Fin 4))) → Fin (d s.1)) ≃ Fin (d 0) × Fin (d 3) where
  toFun x := (x ⟨0, by decide⟩, x ⟨3, by decide⟩)
  invFun p s :=
    match s with
    | ⟨0, _⟩ => p.1
    | ⟨3, _⟩ => p.2
    | ⟨1, h⟩ => absurd h (by decide)
    | ⟨2, h⟩ => absurd h (by decide)
  left_inv x := by
    funext ⟨s, hs⟩
    fin_cases s
    · rfl
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · rfl
  right_inv _ := rfl

def c72_e12cc (d : Fin 4 → ℕ) :
    ((s : { s : Fin 4 // s ∉ (({1, 2} : Finset (Fin 4))ᶜ : Finset (Fin 4)) }) → Fin (d s.1)) ≃
      Fin (d 2) × Fin (d 1) where
  toFun x := (x ⟨2, by decide⟩, x ⟨1, by decide⟩)
  invFun p s :=
    match s with
    | ⟨2, _⟩ => p.1
    | ⟨1, _⟩ => p.2
    | ⟨0, h⟩ => absurd h (by decide)
    | ⟨3, h⟩ => absurd h (by decide)
  left_inv x := by
    funext ⟨s, hs⟩
    fin_cases s
    · exact absurd hs (by decide)
    · rfl
    · rfl
    · exact absurd hs (by decide)
  right_inv _ := rfl

lemma c72_E01_E12_pow_S0_S01_le (n : ℕ)
    (A : (s : Fin 4) → Matrix (Fin (powDim4 c67_dE n s)) (Fin (powDim4 c67_dE n s)) ℂ)
    (hA : localInvertible A) :
    let F := localFilterAct A (tensorPow4 c67_E n)
    cutEntropy F {0} + cutEntropy F {0, 1} ≤
      3 * (n : ℝ) + 2 * (Real.log ((n : ℝ) + 1) / Real.log 2) ∧
    cutEntropy F {0, 1} ≤ (n : ℝ) * (Real.log 3 / Real.log 2) := by
  intro F
  let d := powDim4 c67_dE n
  let sZ : ℂ := ((Real.sqrt (tensorNormSq F) : ℝ) : ℂ)⁻¹
  let T : Fin (d 1) → Matrix (Fin (d 0)) (Fin (d 2) × Fin (d 3)) ℂ :=
    fun c a b => sZ * ∑ x1 : Fin (d 1), A 1 c x1 * tensorPow4 c67_E n (c67_mkIdx a x1 b.1 b.2)
  let KA : Matrix (Fin (d 0)) (Fin (d 0)) ℂ := A 0
  let KB : Matrix (Fin (d 2) × Fin (d 3)) (Fin (d 2) × Fin (d 3)) ℂ :=
    Matrix.kroneckerMap (· * ·) (A 2) (A 3)
  have hKA : IsUnit KA.det := c64_isUnit_det_of_localInvertible A hA 0
  have hKB : IsUnit KB.det :=
    c65_kronecker_isUnit_det (A 2) (A 3)
      (c64_isUnit_det_of_localInvertible A hA 2)
      (c64_isUnit_det_of_localInvertible A hA 3)
  have hM : ∀ c i0 (b : Fin (d 2) × Fin (d 3)),
      (KA * T c * KB.transpose) i0 b = normalizeTensor F (c67_mkIdx i0 c b.1 b.2) := by
    intro c i0 ⟨i2, i3⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp only [KA, KB, T, F, sZ, Matrix.kroneckerMap_apply, normalizeTensor, div_eq_inv_mul,
      c68_localFilterAct_mkIdx, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => arg 2; ext x2; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x0; arg 2; ext x2; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x0; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hcombA : ∀ a b c,
      combineIdx ({0} : Finset (Fin 4)) ((c68_e0 d).symm a) ((c68_e0c d).symm (b, c)) =
        c67_mkIdx a c b.1 b.2 := by
    intro a b c
    funext s
    fin_cases s <;>
      simp only [combineIdx, c68_e0, c68_e0c, c67_mkIdx, Equiv.coe_fn_symm_mk] <;>
      split_ifs with h <;> first | rfl | (exfalso; revert h; decide)
  have hcombB : ∀ b a c,
      combineIdx (({0, 1} : Finset (Fin 4))ᶜ : Finset (Fin 4))
        ((c72_e01c d).symm b) ((c72_e01cc d).symm (a, c)) =
        c67_mkIdx a c b.1 b.2 := by
    intro b a c
    funext s
    fin_cases s <;>
      simp only [combineIdx, c72_e01c, c72_e01cc, c67_mkIdx, Equiv.coe_fn_symm_mk] <;>
      split_ifs with h <;> first | rfl | (exfalso; revert h; decide)
  have hRA : Matrix.reindex (c68_e0 d) (c68_e0 d) (reducedDensityMatrix F {0}) =
      ∑ c : Fin (d 1), (KA * T c * KB.transpose) * (KA * T c * KB.transpose).conjTranspose := by
    ext a₁ a₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, reducedDensityMatrix, Matrix.sum_apply]
    rw [← Fintype.sum_equiv (c68_e0c d).symm _ _ (fun p => by rw [hcombA a₁ p.1 p.2, hcombA a₂ p.1 p.2])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    simp only [Matrix.conjTranspose_apply]
    rw [hM c a₁ b, hM c a₂ b]
  have hRB : Matrix.reindex (c72_e01c d) (c72_e01c d) (reducedDensityMatrix F ({0, 1} : Finset (Fin 4))ᶜ) =
      ∑ c : Fin (d 1), (KA * T c * KB.transpose).transpose * (KA * T c * KB.transpose).transpose.conjTranspose := by
    ext b₁ b₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, reducedDensityMatrix, Matrix.sum_apply]
    rw [← Fintype.sum_equiv (c72_e01cc d).symm _ _ (fun p => by rw [hcombB b₁ p.1 p.2, hcombB b₂ p.1 p.2])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hM c a b₁, hM c a b₂]
  have hnorm : ∑ c : Fin (d 1), ∑ a : Fin (d 0), ∑ b : Fin (d 2) × Fin (d 3),
      Complex.normSq ((KA * T c * KB.transpose) a b) = 1 := by
    have hZpos : 0 < tensorNormSq F :=
      c67_tensorNormSq_pos (c64_localFilterAct_ne_zero_of_localInvertible A hA (c69_tensorPow_ne_zero n))
    have hterm : ∀ c a (b : Fin (d 2) × Fin (d 3)),
        Complex.normSq ((KA * T c * KB.transpose) a b) =
          ‖F (c67_mkIdx a c b.1 b.2)‖ ^ 2 / tensorNormSq F := by
      intro c a b
      rw [hM c a b, normalizeTensor, map_div₀, Complex.normSq_eq_norm_sq,
        Complex.normSq_ofReal, Real.mul_self_sqrt (le_of_lt hZpos)]
    simp_rw [hterm, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hsum : (∑ a : Fin (d 0), ∑ c : Fin (d 1), ∑ b : Fin (d 2) × Fin (d 3),
        ‖F (c67_mkIdx a c b.1 b.2)‖ ^ 2) = tensorNormSq F := by
      symm
      simp only [tensorNormSq]
      rw [← Fintype.sum_equiv (c67_idxEquiv d)
        (fun p => ‖F (c67_mkIdx p.1 p.2.1 p.2.2.1 p.2.2.2)‖ ^ 2)
        (fun idx => ‖F idx‖ ^ 2) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hsum, div_self (ne_of_gt hZpos)]
  refine c71_cutEntropy_coupled_and_rank_bound F {0} {0, 1}
    (c68_e0 d) (c72_e01c d) n T KA KB hKA hKB (c67_w0 n) (c67_w23 n)
    (fun k => le_of_eq (c71_w0_card n k))
    (fun k => le_of_eq (c71_w23_card n k))
    ?_ ?_ hRA hRB hnorm
  · intro c a ⟨b2, b3⟩ hb
    dsimp only [T]
    rw [Finset.sum_eq_zero, mul_zero]
    intro x1 _
    by_cases h0 : tensorPow4 c67_E n (c67_mkIdx a x1 b2 b3) = 0
    · rw [h0, mul_zero]
    · have hs := (c67_pow_E_supp n (c67_mkIdx a x1 b2 b3) h0).1.1
      simp only [c67_mkIdx] at hs
      have hb0 : (c67_w23 n (b2, b3)).1 = 0 := by rw [hb]; rfl
      omega
  · intro c a ⟨b2, b3⟩ hlt
    dsimp only [T]
    rw [Finset.sum_eq_zero, mul_zero]
    intro x1 _
    by_cases h0 : tensorPow4 c67_E n (c67_mkIdx a x1 b2 b3) = 0
    · rw [h0, mul_zero]
    · have hs := (c67_pow_E_supp n (c67_mkIdx a x1 b2 b3) h0).1.2
      simp only [c67_mkIdx] at hs
      omega

lemma c72_E01_E12_pow_S2_S12_le (n : ℕ)
    (A : (s : Fin 4) → Matrix (Fin (powDim4 c67_dE n s)) (Fin (powDim4 c67_dE n s)) ℂ)
    (hA : localInvertible A) :
    let F := localFilterAct A (tensorPow4 c67_E n)
    cutEntropy F {2} + cutEntropy F {1, 2} ≤
      3 * (n : ℝ) + 2 * (Real.log ((n : ℝ) + 1) / Real.log 2) ∧
    cutEntropy F {1, 2} ≤ (n : ℝ) * (Real.log 3 / Real.log 2) := by
  intro F
  let d := powDim4 c67_dE n
  let sZ : ℂ := ((Real.sqrt (tensorNormSq F) : ℝ) : ℂ)⁻¹
  let T : Fin (d 1) → Matrix (Fin (d 2)) (Fin (d 0) × Fin (d 3)) ℂ :=
    fun c a b => sZ * ∑ x1 : Fin (d 1), A 1 c x1 * tensorPow4 c67_E n (c67_mkIdx b.1 x1 a b.2)
  let KA : Matrix (Fin (d 2)) (Fin (d 2)) ℂ := A 2
  let KB : Matrix (Fin (d 0) × Fin (d 3)) (Fin (d 0) × Fin (d 3)) ℂ :=
    Matrix.kroneckerMap (· * ·) (A 0) (A 3)
  have hKA : IsUnit KA.det := c64_isUnit_det_of_localInvertible A hA 2
  have hKB : IsUnit KB.det :=
    c65_kronecker_isUnit_det (A 0) (A 3)
      (c64_isUnit_det_of_localInvertible A hA 0)
      (c64_isUnit_det_of_localInvertible A hA 3)
  have hM : ∀ c i2 (b : Fin (d 0) × Fin (d 3)),
      (KA * T c * KB.transpose) i2 b = normalizeTensor F (c67_mkIdx b.1 c i2 b.2) := by
    intro c i2 ⟨i0, i3⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp only [KA, KB, T, F, sZ, Matrix.kroneckerMap_apply, normalizeTensor, div_eq_inv_mul,
      c68_localFilterAct_mkIdx, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => arg 2; ext x0; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x0; arg 2; ext x2; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x0; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hcombA : ∀ a b c,
      combineIdx ({2} : Finset (Fin 4)) ((c68_e2 d).symm a) ((c68_e2c d).symm (b, c)) =
        c67_mkIdx b.1 c a b.2 := by
    intro a b c
    funext s
    fin_cases s <;>
      simp only [combineIdx, c68_e2, c68_e2c, c67_mkIdx, Equiv.coe_fn_symm_mk] <;>
      split_ifs with h <;> first | rfl | (exfalso; revert h; decide)
  have hcombB : ∀ b a c,
      combineIdx (({1, 2} : Finset (Fin 4))ᶜ : Finset (Fin 4))
        ((c72_e12c d).symm b) ((c72_e12cc d).symm (a, c)) =
        c67_mkIdx b.1 c a b.2 := by
    intro b a c
    funext s
    fin_cases s <;>
      simp only [combineIdx, c72_e12c, c72_e12cc, c67_mkIdx, Equiv.coe_fn_symm_mk] <;>
      split_ifs with h <;> first | rfl | (exfalso; revert h; decide)
  have hRA : Matrix.reindex (c68_e2 d) (c68_e2 d) (reducedDensityMatrix F {2}) =
      ∑ c : Fin (d 1), (KA * T c * KB.transpose) * (KA * T c * KB.transpose).conjTranspose := by
    ext a₁ a₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, reducedDensityMatrix, Matrix.sum_apply]
    rw [← Fintype.sum_equiv (c68_e2c d).symm _ _ (fun p => by rw [hcombA a₁ p.1 p.2, hcombA a₂ p.1 p.2])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    simp only [Matrix.conjTranspose_apply]
    rw [hM c a₁ b, hM c a₂ b]
  have hRB : Matrix.reindex (c72_e12c d) (c72_e12c d) (reducedDensityMatrix F ({1, 2} : Finset (Fin 4))ᶜ) =
      ∑ c : Fin (d 1), (KA * T c * KB.transpose).transpose * (KA * T c * KB.transpose).transpose.conjTranspose := by
    ext b₁ b₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, reducedDensityMatrix, Matrix.sum_apply]
    rw [← Fintype.sum_equiv (c72_e12cc d).symm _ _ (fun p => by rw [hcombB b₁ p.1 p.2, hcombB b₂ p.1 p.2])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hM c a b₁, hM c a b₂]
  have hnorm : ∑ c : Fin (d 1), ∑ a : Fin (d 2), ∑ b : Fin (d 0) × Fin (d 3),
      Complex.normSq ((KA * T c * KB.transpose) a b) = 1 := by
    have hZpos : 0 < tensorNormSq F :=
      c67_tensorNormSq_pos (c64_localFilterAct_ne_zero_of_localInvertible A hA (c69_tensorPow_ne_zero n))
    have hterm : ∀ c a (b : Fin (d 0) × Fin (d 3)),
        Complex.normSq ((KA * T c * KB.transpose) a b) =
          ‖F (c67_mkIdx b.1 c a b.2)‖ ^ 2 / tensorNormSq F := by
      intro c a b
      rw [hM c a b, normalizeTensor, map_div₀, Complex.normSq_eq_norm_sq,
        Complex.normSq_ofReal, Real.mul_self_sqrt (le_of_lt hZpos)]
    simp_rw [hterm, ← Finset.sum_div]
    have hsum : (∑ c : Fin (d 1), ∑ a : Fin (d 2), ∑ b : Fin (d 0) × Fin (d 3),
        ‖F (c67_mkIdx b.1 c a b.2)‖ ^ 2) = tensorNormSq F := by
      calc
        ∑ c : Fin (d 1), ∑ a : Fin (d 2), ∑ b : Fin (d 0) × Fin (d 3), ‖F (c67_mkIdx b.1 c a b.2)‖ ^ 2
          = ∑ c : Fin (d 1), ∑ a : Fin (d 2), ∑ i0 : Fin (d 0), ∑ i3 : Fin (d 3),
              ‖F (c67_mkIdx i0 c a i3)‖ ^ 2 := by
            simp_rw [Fintype.sum_prod_type]
        _ = ∑ c : Fin (d 1), ∑ i0 : Fin (d 0), ∑ a : Fin (d 2), ∑ i3 : Fin (d 3),
              ‖F (c67_mkIdx i0 c a i3)‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i0 : Fin (d 0), ∑ c : Fin (d 1), ∑ a : Fin (d 2), ∑ i3 : Fin (d 3),
              ‖F (c67_mkIdx i0 c a i3)‖ ^ 2 := Finset.sum_comm
        _ = tensorNormSq F := by
            symm
            simp only [tensorNormSq]
            rw [← Fintype.sum_equiv (c67_idxEquiv d)
              (fun p => ‖F (c67_mkIdx p.1 p.2.1 p.2.2.1 p.2.2.2)‖ ^ 2)
              (fun idx => ‖F idx‖ ^ 2) (fun _ => rfl)]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i0 _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Fintype.sum_prod_type]
    rw [hsum, div_self (ne_of_gt hZpos)]
  refine c71_cutEntropy_coupled_and_rank_bound F {2} {1, 2}
    (c68_e2 d) (c72_e12c d) n T KA KB hKA hKB (c67_w2 n) (c67_w03 n)
    (fun k => le_of_eq (c71_w2_card n k))
    (fun k => le_of_eq (c71_w03_card n k))
    ?_ ?_ hRA hRB hnorm
  · intro c a ⟨b0, b3⟩ hb
    dsimp only [T]
    rw [Finset.sum_eq_zero, mul_zero]
    intro x1 _
    by_cases h0 : tensorPow4 c67_E n (c67_mkIdx b0 x1 a b3) = 0
    · rw [h0, mul_zero]
    · have hs := (c67_pow_E_supp n (c67_mkIdx b0 x1 a b3) h0).2.1
      simp only [c67_mkIdx] at hs
      have hb0 : (c67_w03 n (b0, b3)).1 = 0 := by rw [hb]; rfl
      omega
  · intro c a ⟨b0, b3⟩ hlt
    dsimp only [T]
    rw [Finset.sum_eq_zero, mul_zero]
    intro x1 _
    by_cases h0 : tensorPow4 c67_E n (c67_mkIdx b0 x1 a b3) = 0
    · rw [h0, mul_zero]
    · have hs := (c67_pow_E_supp n (c67_mkIdx b0 x1 a b3) h0).2.2
      simp only [c67_mkIdx] at hs
      omega

lemma c72_E01_E12_pow_crofton_le (n : ℕ)
    (A : (s : Fin 4) → Matrix (Fin (powDim4 c67_dE n s)) (Fin (powDim4 c67_dE n s)) ℂ)
    (hA : localInvertible A) :
    squareCroftonEntropy (localFilterAct A (tensorPow4 c67_E n)) ≤
      (n : ℝ) * (9 * (1 - Real.sqrt 2 / 2) + 2 * (3 * Real.sqrt 2 / 2 - 2) * (Real.log 3 / Real.log 2)) +
        (4 * (1 - Real.sqrt 2 / 2)) * (Real.log ((n : ℝ) + 1) / Real.log 2) + 0 := by
  let F := localFilterAct A (tensorPow4 c67_E n)
  rw [c66_api_probe_sq]
  have h0 := c72_E01_E12_pow_S0_S01_le n A hA
  have h2 := c72_E01_E12_pow_S2_S12_le n A hA
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h1 : cutEntropy F {1} ≤ 2 * (n : ℝ) := by
    have hc := c4_cutEntropy_le_log_card F {1}
    rw [c67_card_sing_eq (1 : Fin 4), c67_powDim_eq_pow c67_dE 1 n] at hc
    have hd1 : c67_dE 1 = 4 := rfl
    rw [hd1] at hc
    have h4 : (((4 : ℕ) ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (2 * n) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul]
      norm_num
    rw [h4, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlog2] at hc
    exact hc
  have h3 : cutEntropy F {3} ≤ (n : ℝ) := by
    have hc := c4_cutEntropy_le_log_card F {3}
    rw [c67_card_sing_eq (3 : Fin 4), c67_powDim_eq_pow c67_dE 3 n] at hc
    have hd3 : c67_dE 3 = 2 := rfl
    rw [hd3, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _ hlog2] at hc
    exact hc
  exact c71_crofton_lincomb_le n (cutEntropy F {0}) (cutEntropy F {1})
    (cutEntropy F {2}) (cutEntropy F {3}) (cutEntropy F {0, 1}) (cutEntropy F {1, 2})
    h0.1 h0.2 h2.1 h2.2 h1 h3

theorem c72_regSquareCroftonPrice_E01_directSum_E12_le :
    qte_regSquareCroftonPrice (directSum E01 E12) ≤
      9 * (1 - Real.sqrt 2 / 2) + 2 * (3 * Real.sqrt 2 / 2 - 2) * (Real.log 3 / Real.log 2) :=
  (c71_regPrice_le_and_lt_naive_of_pow_crofton_bound c67_E c67_E_ne_zero
    (fun n _ A hA => c72_E01_E12_pow_crofton_le n A hA)).1

theorem c72_regPrice_E01_directSum_E12_lt_naive :
    qte_regSquareCroftonPrice (directSum E01 E12) <
      (1 - Real.sqrt 2 / 2) * (3 + 2 * (Real.log 3 / Real.log 2)) +
        2 * (Real.sqrt 2 - 1) * (Real.log 3 / Real.log 2) :=
  lt_of_le_of_lt c72_regSquareCroftonPrice_E01_directSum_E12_le c65_E01_E12_bound_lt_naive

lemma c73_shannon_le_of_bucket_card {α : Type*} [Fintype α] [DecidableEq α]
    {K : ℕ} (hK : 1 ≤ K) (p : α → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1)
    (blk : α → Fin K) (α₀ β : ℝ)
    (hcard : ∀ j : Fin K,
      ((Finset.univ.filter (fun a => blk a = j)).card : ℝ) ≤
        (2 : ℝ) ^ (α₀ + β * (j.1 : ℝ))) :
    -(∑ a : α, p a * Real.log (p a) / Real.log 2) ≤
      Real.log (K : ℝ) / Real.log 2 + α₀ + β * ∑ a : α, p a * ((blk a).1 : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let q : α → ℝ := fun a => (K : ℝ)⁻¹ * (2 : ℝ) ^ (-(α₀ + β * ((blk a).1 : ℝ)))
  have hq_pos : ∀ a, 0 < q a := fun a => by dsimp only [q]; positivity
  have hq_sum : ∑ a : α, q a ≤ 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := blk) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ j : Fin K,
        ∑ a ∈ Finset.univ.filter (fun a => blk a = j), q a ≤ (K : ℝ)⁻¹ := by
      intro j
      have heq : ∑ a ∈ Finset.univ.filter (fun a => blk a = j), q a =
          ((Finset.univ.filter (fun a => blk a = j)).card : ℝ) *
            ((K : ℝ)⁻¹ * (2 : ℝ) ^ (-(α₀ + β * (j.1 : ℝ)))) := by
        calc ∑ a ∈ Finset.univ.filter (fun a => blk a = j), q a
            = ∑ _a ∈ Finset.univ.filter (fun a => blk a = j),
                ((K : ℝ)⁻¹ * (2 : ℝ) ^ (-(α₀ + β * (j.1 : ℝ)))) := by
              refine Finset.sum_congr rfl (fun a ha => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              dsimp only [q]; rw [ha]
          _ = ((Finset.univ.filter (fun a => blk a = j)).card : ℝ) *
                ((K : ℝ)⁻¹ * (2 : ℝ) ^ (-(α₀ + β * (j.1 : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [heq]
      calc ((Finset.univ.filter (fun a => blk a = j)).card : ℝ) *
              ((K : ℝ)⁻¹ * (2 : ℝ) ^ (-(α₀ + β * (j.1 : ℝ))))
          ≤ (2 : ℝ) ^ (α₀ + β * (j.1 : ℝ)) *
              ((K : ℝ)⁻¹ * (2 : ℝ) ^ (-(α₀ + β * (j.1 : ℝ)))) :=
            mul_le_mul_of_nonneg_right (hcard j) (by positivity)
        _ = (K : ℝ)⁻¹ * ((2 : ℝ) ^ (α₀ + β * (j.1 : ℝ)) *
              (2 : ℝ) ^ (-(α₀ + β * (j.1 : ℝ)))) := by ring
        _ = (K : ℝ)⁻¹ * 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
        _ = (K : ℝ)⁻¹ := mul_one _
    calc ∑ j : Fin K, ∑ a ∈ Finset.univ.filter (fun a => blk a = j), q a
        ≤ ∑ _j : Fin K, (K : ℝ)⁻¹ := Finset.sum_le_sum (fun j _ => hfib j)
      _ = (K : ℝ) * (K : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hK_pos.ne'
  have hgibbs : ∀ a : α, p a * Real.log (q a) - p a * Real.log (p a) ≤ q a - p a := by
    intro a
    rcases eq_or_lt_of_le (hp0 a) with h0 | hpos
    · rw [← h0]; simp only [zero_mul, sub_zero]; exact (hq_pos a).le
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (hq_pos a) hpos)
      rw [Real.log_div (hq_pos a).ne' hpos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      have h3 : p a * (q a / p a - 1) = q a - p a := by field_simp [hpos.ne']
      linarith
  have hsum_gibbs : ∑ a : α, (p a * Real.log (q a) - p a * Real.log (p a)) ≤ 0 := by
    calc ∑ a : α, (p a * Real.log (q a) - p a * Real.log (p a))
        ≤ ∑ a : α, (q a - p a) := Finset.sum_le_sum (fun a _ => hgibbs a)
      _ = (∑ a : α, q a) - ∑ a : α, p a := Finset.sum_sub_distrib _ _
      _ ≤ 1 - 1 := by linarith
      _ = 0 := sub_self 1
  have hlogq : ∀ a : α, Real.log (q a) =
      -Real.log (K : ℝ) - (α₀ + β * ((blk a).1 : ℝ)) * Real.log 2 := by
    intro a
    dsimp only [q]
    rw [Real.log_mul (inv_ne_zero hK_pos.ne') (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_inv, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    ring
  have hsum_logq : -(∑ a : α, p a * Real.log (q a)) =
      Real.log (K : ℝ) + α₀ * Real.log 2 +
        β * Real.log 2 * ∑ a : α, p a * ((blk a).1 : ℝ) := by
    have h1 : ∑ a : α, p a * Real.log (q a) =
        (-Real.log (K : ℝ) - α₀ * Real.log 2) * (∑ a : α, p a) -
          β * Real.log 2 * (∑ a : α, p a * ((blk a).1 : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hlogq a]; ring
    rw [h1, hp1]; ring
  have hmain : -(∑ a : α, p a * Real.log (p a)) ≤
      Real.log (K : ℝ) + α₀ * Real.log 2 +
        β * Real.log 2 * ∑ a : α, p a * ((blk a).1 : ℝ) := by
    rw [Finset.sum_sub_distrib] at hsum_gibbs
    linarith
  have hdiv : -(∑ a : α, p a * Real.log (p a) / Real.log 2) =
      (-(∑ a : α, p a * Real.log (p a))) / Real.log 2 := by
    rw [← Finset.sum_div, neg_div]
  rw [hdiv, div_le_iff₀ hlog2]
  have hrhs : (Real.log (K : ℝ) / Real.log 2 + α₀ +
      β * ∑ a : α, p a * ((blk a).1 : ℝ)) * Real.log 2 =
      Real.log (K : ℝ) + α₀ * Real.log 2 +
        β * Real.log 2 * ∑ a : α, p a * ((blk a).1 : ℝ) := by
    have h2 : Real.log (K : ℝ) / Real.log 2 * Real.log 2 = Real.log (K : ℝ) :=
      div_mul_cancel₀ _ hlog2.ne'
    nlinarith
  linarith

lemma c73_flag_unitary_le_exists (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → Fin (m + 1)) (A : Matrix α α ℂ) (hA : IsUnit A.det) :
    ∃ (V : Matrix α α ℂ) (blk : α → Fin (m + 1)),
      V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1 ∧
      (∀ j : Fin (m + 1),
        (Finset.univ.filter (fun a => blk a = j)).card ≤
          (Finset.univ.filter (fun x => w x = j)).card) ∧
      (∀ y x : α, (w x).1 < (blk y).1 → (V.conjTranspose * A) y x = 0) := by
  let flip : Fin (m + 1) → Fin (m + 1) := fun j => ⟨m - j.1, by omega⟩
  have hflip_inv : ∀ j : Fin (m + 1), flip (flip j) = j := fun j => by
    apply Fin.ext; dsimp only [flip]; omega
  obtain ⟨V, blk', hV1, hV2, hcard', hvan'⟩ :=
    c64_flag_unitary_exists m (fun x => flip (w x)) A hA
  refine ⟨V, fun y => flip (blk' y), hV1, hV2, ?_, ?_⟩
  · intro j
    have heq1 : (Finset.univ.filter (fun a => flip (blk' a) = j)) =
        (Finset.univ.filter (fun a => blk' a = flip j)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; rw [← h, hflip_inv]
      · intro h; rw [h, hflip_inv]
    have heq2 : (Finset.univ.filter (fun x => flip (w x) = flip j)) =
        (Finset.univ.filter (fun x => w x = j)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; have := congrArg flip h; simpa only [hflip_inv] using this
      · intro h; rw [h]
    rw [heq1, ← heq2]
    exact hcard' (flip j)
  · intro y x hlt
    apply hvan' y x
    dsimp only [flip] at hlt ⊢
    omega

lemma c73_localFilter_support_sum_le {d : Fin 4 → ℕ} (T : Tensor 4 d)
    (M : (s : Fin 4) → Matrix (Fin (d s)) (Fin (d s)) ℂ)
    (w blk : (s : Fin 4) → Fin (d s) → ℕ) (B : ℕ)
    (hvan : ∀ s y x, w s x < blk s y → M s y x = 0)
    (hsupp : ∀ x, T x ≠ 0 → ∑ s : Fin 4, w s (x s) ≤ B) :
    ∀ y, localFilterAct M T y ≠ 0 → ∑ s : Fin 4, blk s (y s) ≤ B := by
  intro y hy
  by_contra hgt
  have hgt' : B < ∑ s : Fin 4, blk s (y s) := lt_of_not_ge hgt
  apply hy
  dsimp only [localFilterAct]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases hTx : T x = 0
  · rw [hTx, mul_zero]
  · have hwx : ∑ s : Fin 4, w s (x s) ≤ B := hsupp x hTx
    have hex : ∃ s : Fin 4, w s (x s) < blk s (y s) := by
      by_contra hall
      have hall' : ∀ s : Fin 4, blk s (y s) ≤ w s (x s) := fun s =>
        le_of_not_gt (fun h => hall ⟨s, h⟩)
      have hle : ∑ s : Fin 4, blk s (y s) ≤ ∑ s : Fin 4, w s (x s) :=
        Finset.sum_le_sum (fun s _ => hall' s)
      omega
    obtain ⟨s₀, hs₀⟩ := hex
    have hprod : ∏ s : Fin 4, M s (y s) (x s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s₀) (hvan s₀ (y s₀) (x s₀) hs₀)
    rw [hprod, zero_mul]

lemma c73_four_site_marginal_shannon_sum_le {d : Fin 4 → ℕ} {K B : ℕ} (hK : 1 ≤ K)
    (P : (∀ s : Fin 4, Fin (d s)) → ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (blk : (s : Fin 4) → Fin (d s) → Fin K) (α₀ β : ℝ) (hβ : 0 ≤ β)
    (hcard : ∀ s j, ((Finset.univ.filter (fun i => blk s i = j)).card : ℝ) ≤
      (2 : ℝ) ^ (α₀ + β * (j.1 : ℝ)))
    (hsupp : ∀ x, P x ≠ 0 → ∑ s : Fin 4, (blk s (x s)).1 ≤ B) :
    ∑ s : Fin 4,
      -(∑ i : Fin (d s),
        (∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (d t) => x s = i), P x) *
        Real.log (∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (d t) => x s = i), P x) /
          Real.log 2) ≤
      4 * (Real.log (K : ℝ) / Real.log 2 + α₀) + β * (B : ℝ) := by
  have hs : ∀ s : Fin 4,
      -(∑ i : Fin (d s),
        (∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (d t) => x s = i), P x) *
        Real.log (∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (d t) => x s = i), P x) /
          Real.log 2) ≤
      Real.log (K : ℝ) / Real.log 2 + α₀ +
        β * ∑ x : (∀ t : Fin 4, Fin (d t)), P x * ((blk s (x s)).1 : ℝ) := by
    intro s
    let ps : Fin (d s) → ℝ := fun i =>
      ∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (d t) => x s = i), P x
    have hps0 : ∀ i, 0 ≤ ps i := fun i => Finset.sum_nonneg (fun x _ => hP0 x)
    have hps1 : ∑ i : Fin (d s), ps i = 1 := by
      rw [← hP1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun x : ∀ t : Fin 4, Fin (d t) => x s) (fun _ _ => Finset.mem_univ _)]
    have h1 := c73_shannon_le_of_bucket_card hK ps hps0 hps1 (blk s) α₀ β (hcard s)
    have hexp : ∑ i : Fin (d s), ps i * ((blk s i).1 : ℝ) =
        ∑ x : (∀ t : Fin 4, Fin (d t)), P x * ((blk s (x s)).1 : ℝ) := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun x : ∀ t : Fin 4, Fin (d t) => x s) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [ps]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hx]
    rw [hexp] at h1
    exact h1
  have hsum_blk : ∑ s : Fin 4, ∑ x : (∀ t : Fin 4, Fin (d t)), P x * ((blk s (x s)).1 : ℝ) ≤
      (B : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ x : (∀ t : Fin 4, Fin (d t)), ∑ s : Fin 4, P x * ((blk s (x s)).1 : ℝ)
        ≤ ∑ x : (∀ t : Fin 4, Fin (d t)), P x * (B : ℝ) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          rw [← Finset.mul_sum]
          by_cases hPx : P x = 0
          · rw [hPx, zero_mul, zero_mul]
          · apply mul_le_mul_of_nonneg_left _ (hP0 x)
            have hle : ∑ s : Fin 4, (blk s (x s)).1 ≤ B := hsupp x hPx
            rw [← Nat.cast_sum]
            exact Nat.cast_le.mpr hle
      _ = (∑ x : (∀ t : Fin 4, Fin (d t)), P x) * (B : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (B : ℝ) := by rw [hP1, one_mul]
  calc ∑ s : Fin 4,
        -(∑ i : Fin (d s),
          (∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (d t) => x s = i), P x) *
          Real.log (∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (d t) => x s = i), P x) /
            Real.log 2)
      ≤ ∑ s : Fin 4, (Real.log (K : ℝ) / Real.log 2 + α₀ +
          β * ∑ x : (∀ t : Fin 4, Fin (d t)), P x * ((blk s (x s)).1 : ℝ)) :=
        Finset.sum_le_sum (fun s _ => hs s)
    _ = (∑ _s : Fin 4, (Real.log (K : ℝ) / Real.log 2 + α₀)) +
          ∑ s : Fin 4, β * ∑ x : (∀ t : Fin 4, Fin (d t)), P x * ((blk s (x s)).1 : ℝ) :=
        Finset.sum_add_distrib
    _ = 4 * (Real.log (K : ℝ) / Real.log 2 + α₀) +
          β * ∑ s : Fin 4, ∑ x : (∀ t : Fin 4, Fin (d t)), P x * ((blk s (x s)).1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        simp only [Nat.cast_ofNat]
    _ ≤ 4 * (Real.log (K : ℝ) / Real.log 2 + α₀) + β * (B : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_blk hβ
        linarith

lemma c73_unitary_conj_filter_support_sum_le {d : Fin 4 → ℕ} {m B : ℕ}
    (T : Tensor 4 d)
    (A : (s : Fin 4) → Matrix (Fin (d s)) (Fin (d s)) ℂ)
    (hA : ∀ s : Fin 4, IsUnit (A s).det)
    (w : (s : Fin 4) → Fin (d s) → Fin (m + 1))
    (hsupp : ∀ x, T x ≠ 0 → ∑ s : Fin 4, (w s (x s)).1 ≤ B) :
    ∃ (V : (s : Fin 4) → Matrix (Fin (d s)) (Fin (d s)) ℂ)
      (blk : (s : Fin 4) → Fin (d s) → Fin (m + 1)),
      (∀ s, (V s).conjTranspose * V s = 1 ∧ V s * (V s).conjTranspose = 1) ∧
      (∀ s (j : Fin (m + 1)),
        (Finset.univ.filter (fun a => blk s a = j)).card ≤
          (Finset.univ.filter (fun x => w s x = j)).card) ∧
      (∀ y, localFilterAct (fun s => (V s).conjTranspose * A s) T y ≠ 0 →
        ∑ s : Fin 4, (blk s (y s)).1 ≤ B) := by
  have hex : ∀ s : Fin 4,
      ∃ p : Matrix (Fin (d s)) (Fin (d s)) ℂ × (Fin (d s) → Fin (m + 1)),
        p.1.conjTranspose * p.1 = 1 ∧ p.1 * p.1.conjTranspose = 1 ∧
        (∀ j : Fin (m + 1),
          (Finset.univ.filter (fun a => p.2 a = j)).card ≤
            (Finset.univ.filter (fun x => w s x = j)).card) ∧
        (∀ y x : Fin (d s), (w s x).1 < (p.2 y).1 → (p.1.conjTranspose * A s) y x = 0) := by
    intro s
    obtain ⟨Vs, blks, h1, h2, h3, h4⟩ := c73_flag_unitary_le_exists m (w s) (A s) (hA s)
    exact ⟨(Vs, blks), h1, h2, h3, h4⟩
  let P := fun s => Classical.choose (hex s)
  have hP := fun s => Classical.choose_spec (hex s)
  refine ⟨fun s => (P s).1, fun s => (P s).2,
    fun s => ⟨(hP s).1, (hP s).2.1⟩,
    fun s => (hP s).2.2.1, ?_⟩
  exact c73_localFilter_support_sum_le T (fun s => (P s).1.conjTranspose * A s)
    (fun s i => (w s i).1) (fun s i => ((P s).2 i).1) B
    (fun s y x hlt => (hP s).2.2.2 y x hlt) hsupp

lemma c73_W4_bucket_rpow_le (n m : ℕ) (hm : m ≤ n) :
    (Nat.choose n m : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (Real.log ((4 : ℝ) / 3) / Real.log 2) +
        (Real.log 3 / Real.log 2) * (m : ℝ)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have h43_pos : (0 : ℝ) < (4 : ℝ) / 3 := by norm_num
  have h3_pos : (0 : ℝ) < (3 : ℝ) := by norm_num
  have hcm : (Nat.choose n m : ℝ) ≤ ((4 : ℝ) / 3) ^ n * (3 : ℝ) ^ m := by
    have hsum : ∑ i ∈ Finset.range (n + 1),
        ((1 : ℝ) / 3) ^ i * (1 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ) = ((4 : ℝ) / 3) ^ n := by
      rw [← add_pow]
      norm_num
    have hle : ((1 : ℝ) / 3) ^ m * (1 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ) ≤ ((4 : ℝ) / 3) ^ n := by
      rw [← hsum]
      exact Finset.single_le_sum
        (f := fun i => ((1 : ℝ) / 3) ^ i * (1 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ))
        (fun _ _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    simp only [one_pow, mul_one] at hle
    have h3m : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have hmul := mul_le_mul_of_nonneg_right hle h3m.le
    have hcancel : ((1 : ℝ) / 3) ^ m * (Nat.choose n m : ℝ) * (3 : ℝ) ^ m = (Nat.choose n m : ℝ) := by
      have h13 : ((1 : ℝ) / 3) ^ m * (3 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      calc ((1 : ℝ) / 3) ^ m * (Nat.choose n m : ℝ) * (3 : ℝ) ^ m
          = (((1 : ℝ) / 3) ^ m * (3 : ℝ) ^ m) * (Nat.choose n m : ℝ) := by ring
        _ = 1 * (Nat.choose n m : ℝ) := by rw [h13]
        _ = (Nat.choose n m : ℝ) := one_mul _
    linarith
  have h2pow : ∀ x : ℝ, 0 < x → x = (2 : ℝ) ^ (Real.log x / Real.log 2) := by
    intro x hx
    rw [Real.rpow_def_of_pos h2pos, mul_div_cancel₀ _ hlog2.ne', Real.exp_log hx]
  have h43n : ((4 : ℝ) / 3) ^ n =
      (2 : ℝ) ^ ((n : ℝ) * (Real.log ((4 : ℝ) / 3) / Real.log 2)) := by
    conv_lhs => rw [h2pow ((4 : ℝ) / 3) h43_pos]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
    congr 1
    ring
  have h3m : (3 : ℝ) ^ m = (2 : ℝ) ^ ((Real.log 3 / Real.log 2) * (m : ℝ)) := by
    conv_lhs => rw [h2pow 3 h3_pos]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
  rw [h43n, h3m, ← Real.rpow_add h2pos] at hcm
  exact hcm

lemma c73_W4_four_site_marginal_shannon_le {d : Fin 4 → ℕ} (n : ℕ)
    (P : (∀ s : Fin 4, Fin (d s)) → ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (blk : (s : Fin 4) → Fin (d s) → Fin (n + 1))
    (hcard : ∀ s (j : Fin (n + 1)),
      ((Finset.univ.filter (fun i => blk s i = j)).card : ℝ) ≤ (Nat.choose n j.1 : ℝ))
    (hsupp : ∀ x, P x ≠ 0 → ∑ s : Fin 4, (blk s (x s)).1 ≤ n) :
    ∑ s : Fin 4,
      -(∑ i : Fin (d s),
        (∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (d t) => x s = i), P x) *
        Real.log (∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (d t) => x s = i), P x) /
          Real.log 2) ≤
      (n : ℝ) * (8 - 3 * (Real.log 3 / Real.log 2)) +
        4 * (Real.log ((n : ℝ) + 1) / Real.log 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have h1 := c73_four_site_marginal_shannon_sum_le (K := n + 1) (B := n) (by omega)
    P hP0 hP1 blk
    ((n : ℝ) * (Real.log ((4 : ℝ) / 3) / Real.log 2))
    (Real.log 3 / Real.log 2) (div_nonneg hlog3.le hlog2.le)
    (fun s j => le_trans (hcard s j) (c73_W4_bucket_rpow_le n j.1 (Nat.lt_succ_iff.mp j.2)))
    hsupp
  have hlog43 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hlog43_div : Real.log ((4 : ℝ) / 3) / Real.log 2 = 2 - Real.log 3 / Real.log 2 := by
    have h2 : (2 - Real.log 3 / Real.log 2) * Real.log 2 = Real.log ((4 : ℝ) / 3) := by
      rw [hlog43, sub_mul, div_mul_cancel₀ _ hlog2.ne']
    exact (div_eq_iff hlog2.ne').mpr h2.symm
  rw [hlog43_div] at h1
  have hrhs : 4 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 +
        (n : ℝ) * (2 - Real.log 3 / Real.log 2)) +
      (Real.log 3 / Real.log 2) * (n : ℝ) =
      (n : ℝ) * (8 - 3 * (Real.log 3 / Real.log 2)) +
        4 * (Real.log ((n : ℝ) + 1) / Real.log 2) := by
    push_cast
    ring
  rw [hrhs] at h1
  exact h1

lemma c74_tensorNormSq_nonneg {d : Fin 4 → ℕ} (T : Tensor 4 d) :
    0 ≤ tensorNormSq T := by
  unfold tensorNormSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma c74_tensorNormSq_pos {d : Fin 4 → ℕ} {T : Tensor 4 d} (hT : T ≠ 0) :
    0 < tensorNormSq T := by
  have hx : ∃ x, T x ≠ 0 := by
    by_contra h
    exact hT (funext fun x => Classical.not_not.mp fun hx => h ⟨x, hx⟩)
  obtain ⟨x, hx⟩ := hx
  unfold tensorNormSq
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_univ x, pow_pos (norm_pos_iff.mpr hx) 2⟩

lemma c74_normalizeTensor_eq {d : Fin 4 → ℕ} {T : Tensor 4 d} (_hT : T ≠ 0)
    (x : ∀ s : Fin 4, Fin (d s)) :
    normalizeTensor T x = ((Real.sqrt (tensorNormSq T) : ℂ)⁻¹) * T x := by
  unfold normalizeTensor
  try dsimp only
  try split_ifs
  all_goals
    first
    | (exfalso; first
        | exact _hT ‹_›
        | linarith [c74_tensorNormSq_pos _hT, Real.sqrt_pos.mpr (c74_tensorNormSq_pos _hT)]
        | exact absurd (Complex.ofReal_eq_zero.mp ‹_›)
            (ne_of_gt (Real.sqrt_pos.mpr (c74_tensorNormSq_pos _hT)))
        | exact absurd (Complex.ofReal_eq_zero.mp ‹_›) (ne_of_gt (c74_tensorNormSq_pos _hT))
        | grind)
    | (try dsimp only
       try rw [Pi.smul_apply]
       try rw [Complex.real_smul]
       try rw [smul_eq_mul]
       try simp only [div_eq_mul_inv]
       try push_cast
       ring)

lemma c74_rdm_quad_re_nonneg {d : Fin 4 → ℕ} (T : Tensor 4 d) (L : Finset (Fin 4))
    (v : ((s : L) → Fin (d s.1)) → ℂ) :
    0 ≤ (star v ⬝ᵥ (reducedDensityMatrix T L).mulVec v).re := by
  have hval :
      star v ⬝ᵥ (reducedDensityMatrix T L).mulVec v =
        ∑ c : (s : {s : Fin 4 // s ∉ L}) → Fin (d s.1),
          (∑ a : (s : L) → Fin (d s.1), star (v a) * normalizeTensor T (combineIdx L a c)) *
            star (∑ b : (s : L) → Fin (d s.1), star (v b) * normalizeTensor T (combineIdx L b c)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, reducedDensityMatrix,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a _ => by ring
  rw [hval, Complex.re_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  rw [c70_re_mul_star]
  exact Complex.normSq_nonneg _

lemma c74_site_cutEntropy_le_marginal_shannon {d : Fin 4 → ℕ}
    (T : Tensor 4 d) (hT : T ≠ 0) (s : Fin 4) :
    cutEntropy T {s} ≤
      -(∑ i : Fin (d s),
        (∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (d t) => x s = i),
          Complex.normSq (T x) / tensorNormSq T) *
        Real.log (∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (d t) => x s = i),
          Complex.normSq (T x) / tensorNormSq T) / Real.log 2) := by
  have hpsd : ∀ i, 0 ≤ (reducedDensityMatrix_isHermitian T {s}).eigenvalues i := by
    intro i
    rw [Matrix.IsHermitian.eigenvalues_eq]
    exact c74_rdm_quad_re_nonneg T {s} _
  have hdiag := c36_herm_entropy_le_diag_shannon
    (reducedDensityMatrix T {s}) (reducedDensityMatrix_isHermitian T {s}) hpsd
  have hcut :
      cutEntropy T {s} =
        -(∑ i, (reducedDensityMatrix_isHermitian T {s}).eigenvalues i *
          Real.log ((reducedDensityMatrix_isHermitian T {s}).eigenvalues i)) / Real.log 2 := by
    unfold cutEntropy
    rw [← Finset.sum_div, neg_div]
  rw [hcut]
  refine hdiag.trans_eq ?_
  rw [← Finset.sum_div, neg_div]
  congr 1
  congr 1
  let eSite : ((t : ({s} : Finset (Fin 4))) → Fin (d t.1)) ≃ Fin (d s) :=
    { toFun := fun a => a ⟨s, Finset.mem_singleton_self s⟩
      invFun := fun i t => Fin.cast (congrArg d (Finset.mem_singleton.mp t.2).symm) i
      left_inv := fun a => funext fun ⟨u, hu⟩ => by
        have h : u = s := Finset.mem_singleton.mp hu
        subst h; rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eSite.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hentry :
      (reducedDensityMatrix T {s} (eSite.symm i) (eSite.symm i)).re =
        ∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (d t) => x s = i),
          Complex.normSq (T x) / tensorNormSq T := by
    have hre1 :
        (reducedDensityMatrix T {s} (eSite.symm i) (eSite.symm i)).re =
          ∑ c : (t : {t : Fin 4 // t ∉ ({s} : Finset (Fin 4))}) → Fin (d t.1),
            Complex.normSq (T (combineIdx {s} (eSite.symm i) c)) / tensorNormSq T := by
      unfold reducedDensityMatrix
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [c74_normalizeTensor_eq hT, c70_re_mul_star, map_mul, map_inv₀,
        Complex.normSq_ofReal, ← sq, Real.sq_sqrt (c74_tensorNormSq_nonneg T), inv_mul_eq_div]
    rw [hre1]
    refine Finset.sum_bij (fun c _ => combineIdx {s} (eSite.symm i) c) ?_ ?_ ?_ ?_
    · intro c _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold combineIdx
      simp only [Finset.mem_singleton_self, ↓reduceDIte]
      rfl
    · intro c₁ _ c₂ _ hEq
      funext t
      have ht := congrFun hEq t.1
      unfold combineIdx at ht
      simp only [t.2, ↓reduceDIte] at ht
      exact ht
    · intro x hx
      have hxs : x s = i := (Finset.mem_filter.mp hx).2
      refine ⟨fun t => x t.1, Finset.mem_univ _, funext fun u => ?_⟩
      unfold combineIdx
      by_cases hu : u ∈ ({s} : Finset (Fin 4))
      · have hus : u = s := Finset.mem_singleton.mp hu
        subst hus
        simp only [Finset.mem_singleton_self, ↓reduceDIte]
        exact hxs.symm
      · simp only [hu, ↓reduceDIte]
    · intro _ _; rfl
  rw [hentry]

lemma c74_card_wt_eq_choose (n : ℕ) (j : Fin (n + 1)) :
    (Finset.univ.filter (fun v : Fin n → Fin 2 => c35_wt v = j.1)).card =
      Nat.choose n j.1 := by
  have hcard :
      (Finset.univ.filter (fun v : Fin n → Fin 2 => c35_wt v = j.1)).card =
        ((Finset.univ : Finset (Fin n)).powersetCard j.1).card := by
    refine Finset.card_bij (fun v _ => Finset.univ.filter (fun k : Fin n => v k = 1)) ?_ ?_ ?_
    · intro v hv
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [← c36_wt_eq_card]
      exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ hEq
      funext k
      have hk : (v₁ k = 1) ↔ (v₂ k = 1) := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp hEq k
      by_cases h1 : v₁ k = 1
      · rw [h1, hk.mp h1]
      · have h2 : v₂ k ≠ 1 := fun h => h1 (hk.mpr h)
        ext
        have := (v₁ k).isLt
        have := (v₂ k).isLt
        have h1' : (v₁ k).val ≠ 1 := fun h => h1 (Fin.ext h)
        have h2' : (v₂ k).val ≠ 1 := fun h => h2 (Fin.ext h)
        omega
    · intro S hS
      refine ⟨fun k => if k ∈ S then 1 else 0, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [c36_wt_eq_card]
        have hfilt : Finset.univ.filter (fun k : Fin n => (if k ∈ S then (1 : Fin 2) else 0) = 1) = S := by
          ext k
          by_cases hk : k ∈ S <;> simp [hk]
        rw [hfilt]
        exact (Finset.mem_powersetCard.mp hS).2
      · ext k
        by_cases hk : k ∈ S <;> simp [hk]
  rw [hcard, Finset.card_powersetCard, Finset.card_fin]

lemma c74_W4_pow_site_entropy_sum_le (n : ℕ)
    (A : (s : Fin 4) → Matrix (Fin (powDim4 (fun _ => 2) n s))
      (Fin (powDim4 (fun _ => 2) n s)) ℂ)
    (hA : localInvertible A) :
    ∑ s : Fin 4, cutEntropy (localFilterAct A (tensorPow4 W4 n)) {s} ≤
      (n : ℝ) * (8 - 3 * (Real.log 3 / Real.log 2)) +
        4 * (Real.log ((n : ℝ) + 1) / Real.log 2) := by
  let w : (s : Fin 4) → Fin (powDim4 (fun _ => 2) n s) → Fin (n + 1) :=
    fun s i => ⟨c35_wt (c36_powEquiv n s i), by
      rw [c36_wt_eq_card]
      exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n))⟩
  obtain ⟨V, blk, hV, hcard_blk, hsupp_blk⟩ :=
    c73_unitary_conj_filter_support_sum_le (tensorPow4 W4 n) A
      (c64_isUnit_det_of_localInvertible A hA) w
      (fun x hx => le_of_eq (c36_w4_pow_support n x hx))
  let Y := localFilterAct (fun s => (V s).conjTranspose * A s) (tensorPow4 W4 n)
  have hY_eq : Y = localFilterAct (fun s => (V s).conjTranspose)
      (localFilterAct A (tensorPow4 W4 n)) :=
    c64_localFilterAct_mul (fun s => (V s).conjTranspose) A (tensorPow4 W4 n)
  have hV_unit : ∀ s, (V s).conjTranspose * ((V s).conjTranspose).conjTranspose = 1 ∧
      ((V s).conjTranspose).conjTranspose * (V s).conjTranspose = 1 := by
    intro s
    rw [Matrix.conjTranspose_conjTranspose]
    exact hV s
  have hAT_ne : localFilterAct A (tensorPow4 W4 n) ≠ 0 :=
    c64_localFilterAct_ne_zero_of_localInvertible A hA
      (c24_tensorPow_ne_zero W4 c36_w4_ne_zero n)
  have hV_inv : localInvertible (fun s => (V s).conjTranspose) := fun s =>
    isUnit_iff_exists.mpr ⟨V s, (hV s).1, (hV s).2⟩
  have hY_ne : Y ≠ 0 := by
    rw [hY_eq]
    exact c64_localFilterAct_ne_zero_of_localInvertible _ hV_inv hAT_ne
  have hent_eq : ∀ s : Fin 4,
      cutEntropy (localFilterAct A (tensorPow4 W4 n)) {s} = cutEntropy Y {s} := by
    intro s
    rw [hY_eq, c37_cutEntropy_localFilterAct_unitary _ hV_unit]
  calc ∑ s : Fin 4, cutEntropy (localFilterAct A (tensorPow4 W4 n)) {s}
      = ∑ s : Fin 4, cutEntropy Y {s} := Finset.sum_congr rfl fun s _ => hent_eq s
    _ ≤ ∑ s : Fin 4, -(∑ i : Fin (powDim4 (fun _ => 2) n s),
          (∑ x ∈ Finset.univ.filter (fun x => x s = i),
            Complex.normSq (Y x) / tensorNormSq Y) *
          Real.log (∑ x ∈ Finset.univ.filter (fun x => x s = i),
            Complex.normSq (Y x) / tensorNormSq Y) / Real.log 2) :=
        Finset.sum_le_sum fun s _ => c74_site_cutEntropy_le_marginal_shannon Y hY_ne s
    _ ≤ (n : ℝ) * (8 - 3 * (Real.log 3 / Real.log 2)) +
          4 * (Real.log ((n : ℝ) + 1) / Real.log 2) := by
        refine c73_W4_four_site_marginal_shannon_le n
          (fun x => Complex.normSq (Y x) / tensorNormSq Y)
          (fun x => div_nonneg (Complex.normSq_nonneg _) (c74_tensorNormSq_nonneg Y))
          ?_ blk ?_ ?_
        · rw [← Finset.sum_div]
          have hsum : ∑ i, Complex.normSq (Y i) = tensorNormSq Y := by
            unfold tensorNormSq
            exact Finset.sum_congr rfl fun i _ => (Complex.sq_norm (Y i)).symm
          rw [hsum]
          exact div_self (ne_of_gt (c74_tensorNormSq_pos hY_ne))
        · intro s j
          have hw_card : (Finset.univ.filter (fun i => w s i = j)).card = Nat.choose n j.1 := by
            rw [← c74_card_wt_eq_choose n j]
            refine Finset.card_bij (fun i _ => c36_powEquiv n s i) ?_ ?_ ?_
            · intro i hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                congrArg Fin.val (Finset.mem_filter.mp hi).2⟩
            · intro i₁ _ i₂ _ hEq
              exact (c36_powEquiv n s).injective hEq
            · intro v hv
              refine ⟨(c36_powEquiv n s).symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                Equiv.apply_symm_apply _ _⟩
              exact Fin.ext (by
                change c35_wt (c36_powEquiv n s ((c36_powEquiv n s).symm v)) = j.1
                rw [Equiv.apply_symm_apply]
                exact (Finset.mem_filter.mp hv).2)
          exact_mod_cast (hcard_blk s j).trans_eq hw_card
        · intro x hx
          have hYx : Y x ≠ 0 := by
            intro h0
            apply hx
            rw [h0, map_zero, zero_div]
          exact hsupp_blk x hYx

lemma c74_hasCutRank_W4 (L : Finset (Fin 4)) : HasCutRank W4 L 2 := by
  have hW4_supp : ∀ x : (s : Fin 4) → Fin 2, W4 x ≠ 0 → ∑ s : Fin 4, (x s).val = 1 := by
    intro x hx
    have h1 : tensorPow4 W4 1 (fun s => finProdFinEquiv ((0 : Fin 1), x s)) ≠ 0 := by
      change tensorProd (diagonal 4 1) W4 (fun s => finProdFinEquiv ((0 : Fin 1), x s)) ≠ 0
      unfold tensorProd
      simp only [Equiv.symm_apply_apply]
      have hd : diagonal 4 1 (fun _ : Fin 4 => (0 : Fin 1)) = 1 := by simp [diagonal]
      rw [hd, one_mul]
      exact hx
    have hsup := c36_w4_pow_support 1 (fun s => finProdFinEquiv ((0 : Fin 1), x s)) h1
    refine Eq.trans ?_ hsup
    refine Finset.sum_congr rfl fun s _ => ?_
    have hwt0 : c35_wt (c36_powEquiv 0 s (0 : Fin 1)) = 0 := by
      rw [c36_wt_eq_card]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    have hsnoc : c36_powEquiv 1 s (finProdFinEquiv ((0 : Fin 1), x s)) =
        Fin.snoc (c36_powEquiv 0 s (0 : Fin 1)) (x s) := by
      have htmp : c36_powEquiv 1 s (finProdFinEquiv ((0 : Fin 1), x s)) =
          Fin.snoc (c36_powEquiv 0 s (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 1), x s))).1)
            (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 1), x s))).2 := rfl
      rw [htmp, Equiv.symm_apply_apply]
    rw [hsnoc, c36_wt_snoc, hwt0, zero_add]
  refine ⟨fun k a => if k = 0 then (if ∀ s : L, a s = 0 then 1 else 0)
            else W4 (combineIdx L a (fun _ => 0)),
          fun k c => if k = 0 then W4 (combineIdx L (fun _ => 0) c)
            else (if ∀ s : {s : Fin 4 // s ∉ L}, c s = 0 then 1 else 0), ?_⟩
  intro a c
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
  by_cases ha : ∀ s : L, a s = 0
  · by_cases hc : ∀ s : {s : Fin 4 // s ∉ L}, c s = 0
    · rw [funext ha, funext hc]
      have hzero : W4 (combineIdx (dim := fun _ => 2) L (fun _ => 0) (fun _ => 0)) = 0 := by
        by_contra hne
        have hs := hW4_supp _ hne
        have h0 : ∑ s : Fin 4,
            (combineIdx (dim := fun _ => 2) L (fun _ => 0) (fun _ => 0) s).val = 0 :=
          Finset.sum_eq_zero fun s _ => by unfold combineIdx; split_ifs <;> rfl
        omega
      rw [hzero]
      ring
    · have h1 : (if ∀ s : L, a s = 0 then (1 : ℂ) else 0) = 1 := by
        split_ifs; rfl
      have h2 : (if ∀ s : {s : Fin 4 // s ∉ L}, c s = 0 then (1 : ℂ) else 0) = 0 := by
        split_ifs; rfl
      rw [h1, h2, one_mul, mul_zero, add_zero, funext ha]
  · by_cases hc : ∀ s : {s : Fin 4 // s ∉ L}, c s = 0
    · have h1 : (if ∀ s : L, a s = 0 then (1 : ℂ) else 0) = 0 := by
        split_ifs; rfl
      have h2 : (if ∀ s : {s : Fin 4 // s ∉ L}, c s = 0 then (1 : ℂ) else 0) = 1 := by
        split_ifs; rfl
      rw [h1, h2, zero_mul, mul_one, zero_add, funext hc]
    · have h1 : (if ∀ s : L, a s = 0 then (1 : ℂ) else 0) = 0 := by
        split_ifs; rfl
      have h2 : (if ∀ s : {s : Fin 4 // s ∉ L}, c s = 0 then (1 : ℂ) else 0) = 0 := by
        split_ifs; rfl
      rw [h1, h2, zero_mul, mul_zero, add_zero]
      by_contra hne
      let x : Fin 4 → Fin 2 := combineIdx L a c
      have hs := hW4_supp x hne
      obtain ⟨s₁, hs₁⟩ := Classical.not_forall.mp ha
      obtain ⟨s₂, hs₂⟩ := Classical.not_forall.mp hc
      have hne12 : s₁.1 ≠ s₂.1 := fun hEq => s₂.2 (hEq ▸ s₁.2)
      have hv1 : (x s₁.1).val = 1 := by
        dsimp only [x]
        unfold combineIdx; simp only [s₁.2, ↓reduceDIte]
        change (a s₁).val = 1
        have hlt : (a s₁).val < 2 := (a s₁).isLt
        have hne0 : (a s₁).val ≠ 0 := fun h => hs₁ (Fin.ext h)
        omega
      have hv2 : (x s₂.1).val = 1 := by
        dsimp only [x]
        unfold combineIdx; simp only [s₂.2, ↓reduceDIte]
        change (c s₂).val = 1
        have hlt : (c s₂).val < 2 := (c s₂).isLt
        have hne0 : (c s₂).val ≠ 0 := fun h => hs₂ (Fin.ext h)
        omega
      have hge : 2 ≤ ∑ s : Fin 4, (x s).val := by
        calc 2 = (x s₁.1).val + (x s₂.1).val := by omega
          _ = ∑ s ∈ ({s₁.1, s₂.1} : Finset (Fin 4)), (x s).val := by
              rw [Finset.sum_pair hne12]
          _ ≤ ∑ s : Fin 4, (x s).val :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega

lemma c74_hasCutRank_tensorPow_W4 (L : Finset (Fin 4)) :
    ∀ n : ℕ, HasCutRank (tensorPow4 W4 n) L (2 ^ n)
  | 0 => ⟨fun _ _ => 1, fun _ _ => 1, fun a c => by
      have hdiag : ∀ x : Fin 4 → Fin 1, diagonal 4 1 x = 1 := fun x => by
        have hx : x = fun _ => (0 : Fin 1) := funext fun _ => Subsingleton.elim _ _
        rw [hx]
        simp [diagonal]
      change diagonal 4 1 (combineIdx L a c) = ∑ _ : Fin 1, (1 : ℂ) * 1
      simp only [hdiag, Fin.sum_univ_one, mul_one]⟩
  | n + 1 => by
      obtain ⟨f₁, g₁, h₁⟩ := c74_hasCutRank_tensorPow_W4 L n
      obtain ⟨f₂, g₂, h₂⟩ := c74_hasCutRank_W4 L
      refine ⟨fun k a =>
        f₁ (finProdFinEquiv.symm k).1 (fun s => (finProdFinEquiv.symm (a s)).1) *
        f₂ (finProdFinEquiv.symm k).2 (fun s => (finProdFinEquiv.symm (a s)).2),
        fun k c =>
        g₁ (finProdFinEquiv.symm k).1 (fun s => (finProdFinEquiv.symm (c s)).1) *
        g₂ (finProdFinEquiv.symm k).2 (fun s => (finProdFinEquiv.symm (c s)).2), ?_⟩
      intro a c
      change tensorPow4 W4 n (fun s => (finProdFinEquiv.symm (combineIdx L a c s)).1) *
        W4 (fun s => (finProdFinEquiv.symm (combineIdx L a c s)).2) = _
      have h1_idx : (fun s => (finProdFinEquiv.symm (combineIdx L a c s)).1) =
          combineIdx L (fun s => (finProdFinEquiv.symm (a s)).1)
            (fun s => (finProdFinEquiv.symm (c s)).1) := by
        funext s; unfold combineIdx; split_ifs <;> rfl
      have h2_idx : (fun s => (finProdFinEquiv.symm (combineIdx L a c s)).2) =
          combineIdx L (fun s => (finProdFinEquiv.symm (a s)).2)
            (fun s => (finProdFinEquiv.symm (c s)).2) := by
        funext s; unfold combineIdx; split_ifs <;> rfl
      rw [h1_idx, h2_idx, h₁, h₂, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      rw [← Equiv.sum_comp finProdFinEquiv.symm]
      refine Finset.sum_congr rfl fun k _ => by ring

lemma c74_hasCutRank_localFilterAct {d : Fin 4 → ℕ} {T : Tensor 4 d} {L : Finset (Fin 4)} {r : ℕ}
    (A : (s : Fin 4) → Matrix (Fin (d s)) (Fin (d s)) ℂ) (hT : HasCutRank T L r) :
    HasCutRank (localFilterAct A T) L r := by
  obtain ⟨f, g, hfg⟩ := hT
  refine ⟨fun k a => ∑ a' : (s : L) → Fin (d s.1), (∏ s : L, A s.1 (a s) (a' s)) * f k a',
          fun k c => ∑ c' : (s : {s : Fin 4 // s ∉ L}) → Fin (d s.1),
            (∏ s : {s : Fin 4 // s ∉ L}, A s.1 (c s) (c' s)) * g k c', ?_⟩
  intro a c
  let eSplit : (((s : L) → Fin (d s.1)) × ((s : {s : Fin 4 // s ∉ L}) → Fin (d s.1))) ≃
      (∀ s : Fin 4, Fin (d s)) :=
    { toFun := fun p => combineIdx L p.1 p.2
      invFun := fun x => (fun s => x s.1, fun s => x s.1)
      left_inv := fun ⟨a', c'⟩ => Prod.ext
        (funext fun s => by unfold combineIdx; simp only [s.2, ↓reduceDIte])
        (funext fun s => by unfold combineIdx; simp only [s.2, ↓reduceDIte])
      right_inv := fun x => funext fun s => by unfold combineIdx; dsimp only; split_ifs <;> rfl }
  unfold localFilterAct
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  dsimp only [eSplit]
  have hrew :
      ∀ a' c', (∏ s : Fin 4, A s (combineIdx L a c s) (combineIdx L a' c' s)) *
          T (combineIdx L a' c') =
        ∑ k : Fin r,
          ((∏ s : L, A s.1 (a s) (a' s)) * f k a') *
          ((∏ s : {s : Fin 4 // s ∉ L}, A s.1 (c s) (c' s)) * g k c') := by
    intro a' c'
    have hprod :
        (∏ s : Fin 4, A s (combineIdx L a c s) (combineIdx L a' c' s)) =
          (∏ s : L, A s.1 (a s) (a' s)) *
          (∏ s : {s : Fin 4 // s ∉ L}, A s.1 (c s) (c' s)) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun s : Fin 4 => s ∈ L)]
      congr 1
      · refine Finset.prod_bij (fun s _ => s) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => h) (fun s _ => ⟨s, by simp only [Finset.mem_univ], rfl⟩) fun s _ => ?_
        unfold combineIdx; simp only [s.2, ↓reduceDIte]
      · refine Finset.prod_bij (fun s _ => s) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => h) (fun s _ => ⟨s, Finset.mem_univ _, rfl⟩) fun s _ => ?_
        unfold combineIdx; simp only [s.2, ↓reduceDIte]
    rw [hprod, hfg a' c', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  refine (Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => hrew a' c').trans ?_
  conv_lhs => arg 2; ext a'; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul_sum _ _ _ _).symm

lemma c74_W4_pow_crossing_cut_le (n : ℕ)
    (A : (s : Fin 4) → Matrix (Fin (powDim4 (fun _ => 2) n s))
      (Fin (powDim4 (fun _ => 2) n s)) ℂ)
    (hA : localInvertible A) :
    cutEntropy (localFilterAct A (tensorPow4 W4 n)) {0, 1} ≤ (n : ℝ) ∧
    cutEntropy (localFilterAct A (tensorPow4 W4 n)) {1, 2} ≤ (n : ℝ) := by
  have hcut : ∀ L : Finset (Fin 4),
      cutEntropy (localFilterAct A (tensorPow4 W4 n)) L ≤ (n : ℝ) := by
    intro L
    let Y := localFilterAct A (tensorPow4 W4 n)
    have hY : Y ≠ 0 := c64_localFilterAct_ne_zero_of_localInvertible A hA
      (c24_tensorPow_ne_zero W4 c36_w4_ne_zero n)
    obtain ⟨f, g, hfg⟩ := c74_hasCutRank_localFilterAct A (c74_hasCutRank_tensorPow_W4 L n)
    have hfgY : ∀ a c, Y (combineIdx L a c) = ∑ k, f k a * g k c := hfg
    have hle := c3_cutEntropy_le_log_of_range_span Y hY L f (fun v => by
      refine ⟨fun k => ((Real.sqrt (tensorNormSq Y) : ℂ)⁻¹) *
        ∑ b, (∑ c, g k c * star (normalizeTensor Y (combineIdx L b c))) * v b, ?_⟩
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        reducedDensityMatrix]
      conv_rhs =>
        arg 2; ext b; arg 1; arg 2; ext c
        rw [c74_normalizeTensor_eq hY (combineIdx L a c), hfgY a]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun k _ => by ring)
    have hlog : Real.log ((2 ^ n : ℕ) : ℝ) / Real.log 2 = (n : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _
        (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
    exact hle.trans_eq hlog
  exact ⟨hcut {0, 1}, hcut {1, 2}⟩

theorem c74_regSquareCroftonPrice_W4_eq :
    qte_regSquareCroftonPrice W4 =
      (1 - Real.sqrt 2 / 2) * (8 - 3 * (Real.log 3 / Real.log 2)) +
        2 * (Real.sqrt 2 - 1) := by
  have hsq2_lo : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsq2_hi : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by linarith
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by linarith
  have h_upper : qte_regSquareCroftonPrice W4 ≤
      (1 - Real.sqrt 2 / 2) * (8 - 3 * (Real.log 3 / Real.log 2)) +
        2 * (Real.sqrt 2 - 1) := by
    refine c64_regPrice_le_of_log_const_bound W4 c36_w4_ne_zero
      ((1 - Real.sqrt 2 / 2) * (8 - 3 * (Real.log 3 / Real.log 2)) + 2 * (Real.sqrt 2 - 1))
      (4 * (1 - Real.sqrt 2 / 2)) 0 (by linarith) le_rfl ?_
    intro n _
    refine c64_squareCroftonPrice_le_of_invertible _ _ ?_
    intro A hA
    rw [c42_check_sq_def]
    have h4 := c74_W4_pow_site_entropy_sum_le n A hA
    rw [Fin.sum_univ_four] at h4
    obtain ⟨h01, h12⟩ := c74_W4_pow_crossing_cut_le n A hA
    nlinarith
  have h_lower : (1 - Real.sqrt 2 / 2) * (8 - 3 * (Real.log 3 / Real.log 2)) +
      2 * (Real.sqrt 2 - 1) ≤ qte_regSquareCroftonPrice W4 := by
    have hlo := c31_w4_benchmark.2.1
    unfold w1 w2 at hlo
    linarith
  exact le_antisymm h_upper h_lower

lemma c75_dim_pos_of_ne_zero {d : Fin 4 → ℕ} {T : Tensor 4 d} (hT : T ≠ 0) (s : Fin 4) :
    0 < d s := by
  by_contra h
  apply hT
  funext x
  exact absurd (x s).2 (by omega)

lemma c75_tensorProd_ne_zero {d₁ d₂ : Fin 4 → ℕ} {T : Tensor 4 d₁} {U : Tensor 4 d₂}
    (hT : T ≠ 0) (hU : U ≠ 0) : tensorProd T U ≠ 0 := by
  intro h
  have hT' : ∃ x, T x ≠ 0 := by
    by_contra hall
    exact hT (funext fun x => Classical.byContradiction fun hx => hall ⟨x, hx⟩)
  have hU' : ∃ y, U y ≠ 0 := by
    by_contra hall
    exact hU (funext fun y => Classical.byContradiction fun hy => hall ⟨y, hy⟩)
  rcases hT' with ⟨x, hx⟩
  rcases hU' with ⟨y, hy⟩
  have hxy := congr_fun h (fun s => finProdFinEquiv (x s, y s))
  simp only [tensorProd, Equiv.symm_apply_apply, Pi.zero_apply, mul_eq_zero] at hxy
  exact hxy.elim hx hy

lemma c75_tensorPow_ne_zero {d : Fin 4 → ℕ} {T : Tensor 4 d} (hT : T ≠ 0) :
    ∀ n : ℕ, tensorPow4 T n ≠ 0
  | 0 => c69_tensorPow_ne_zero 0
  | n + 1 => c75_tensorProd_ne_zero (c75_tensorPow_ne_zero hT n) hT

lemma c75_W4_ne_zero : W4 ≠ 0 := by
  intro h
  have h1 := congr_fun h (fun s => if s = 0 then (1 : Fin 2) else 0)
  simp only [Pi.zero_apply] at h1
  unfold W4 at h1
  first
    | norm_num at h1
    | norm_num [Fin.sum_univ_four] at h1
    | norm_num [Finset.card_filter, Fin.sum_univ_four] at h1
    | (have hsq4 : Real.sqrt 4 = 2 := by
         rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
       norm_num [Finset.card_filter, Fin.sum_univ_four, hsq4] at h1)

lemma c75_shannon_le_log_support {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {r : ℕ} (hr : 1 ≤ r) (hcard : (Finset.univ.filter (fun i => p i ≠ 0)).card ≤ r) :
    -(∑ i : α, p i * Real.log (p i) / Real.log 2) ≤ Real.log (r : ℝ) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let S := Finset.univ.filter (fun i : α => p i ≠ 0)
  have hsumS : ∑ i ∈ S, p i = 1 := by
    rw [← hp1]
    refine Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hlogS : ∑ i ∈ S, p i * Real.log (p i) = ∑ i : α, p i * Real.log (p i) := by
    refine Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp only [hi, zero_mul]
  have hstep : ∀ i ∈ S, -p i * Real.log (r : ℝ) - p i * Real.log (p i) ≤ (r : ℝ)⁻¹ - p i := by
    intro i hi
    have hpi_ne : p i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hpi : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpi_ne)
    have hratio : 0 < (r : ℝ)⁻¹ / p i := div_pos (inv_pos.mpr hr_pos) hpi
    have hlog := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div (inv_ne_zero hr_pos.ne') hpi.ne', Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpi.le
    have hexpand : p i * (-Real.log (r : ℝ) - Real.log (p i)) =
        -p i * Real.log (r : ℝ) - p i * Real.log (p i) := by ring
    have hcancel : p i * ((r : ℝ)⁻¹ / p i - 1) = (r : ℝ)⁻¹ - p i := by
      field_simp [hpi.ne']
    linarith
  have hsum_le : ∑ i ∈ S, (-p i * Real.log (r : ℝ) - p i * Real.log (p i)) ≤
      ∑ i ∈ S, ((r : ℝ)⁻¹ - p i) := Finset.sum_le_sum hstep
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_neg_distrib, hsumS, hlogS] at hsum_le
  have hSr : (S.card : ℝ) * (r : ℝ)⁻¹ ≤ 1 := by
    calc (S.card : ℝ) * (r : ℝ)⁻¹ ≤ (r : ℝ) * (r : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (inv_nonneg.mpr hr_pos.le)
      _ = 1 := mul_inv_cancel₀ hr_pos.ne'
  have hnat : -(∑ i : α, p i * Real.log (p i)) ≤ Real.log (r : ℝ) := by linarith
  rw [← Finset.sum_div, ← neg_div]
  exact div_le_div_of_nonneg_right hnat hlog2.le

lemma c76_hasCutRank_tensorProd {dT dU : Fin 4 → ℕ} {T : Tensor 4 dT} {U : Tensor 4 dU}
    {L : Finset (Fin 4)} {rT rU : ℕ}
    (hT : HasCutRank T L rT) (hU : HasCutRank U L rU) :
    HasCutRank (tensorProd T U) L (rT * rU) := by
  rcases hT with ⟨fT, gT, hT⟩
  rcases hU with ⟨fU, gU, hU⟩
  refine ⟨fun k a => fT (finProdFinEquiv.symm k).1 (fun s => (finProdFinEquiv.symm (a s)).1) *
      fU (finProdFinEquiv.symm k).2 (fun s => (finProdFinEquiv.symm (a s)).2),
    fun k c => gT (finProdFinEquiv.symm k).1 (fun s => (finProdFinEquiv.symm (c s)).1) *
      gU (finProdFinEquiv.symm k).2 (fun s => (finProdFinEquiv.symm (c s)).2), ?_⟩
  intro a c
  let x : ∀ s : Fin 4, Fin (dT s * dU s) := combineIdx L a c
  let a1 : (s : L) → Fin (dT s.1) := fun s => (finProdFinEquiv.symm (a s)).1
  let a2 : (s : L) → Fin (dU s.1) := fun s => (finProdFinEquiv.symm (a s)).2
  let c1 : (s : {s // s ∉ L}) → Fin (dT s.1) := fun s => (finProdFinEquiv.symm (c s)).1
  let c2 : (s : {s // s ∉ L}) → Fin (dU s.1) := fun s => (finProdFinEquiv.symm (c s)).2
  have h1 : (fun s : Fin 4 => (finProdFinEquiv.symm (x s)).1) = combineIdx L a1 c1 := by
    funext s; simp only [x, a1, c1, combineIdx]; split_ifs <;> rfl
  have h2 : (fun s : Fin 4 => (finProdFinEquiv.symm (x s)).2) = combineIdx L a2 c2 := by
    funext s; simp only [x, a2, c2, combineIdx]; split_ifs <;> rfl
  calc tensorProd T U x
      = T (fun s => (finProdFinEquiv.symm (x s)).1) *
          U (fun s => (finProdFinEquiv.symm (x s)).2) := rfl
    _ = (∑ i : Fin rT, fT i a1 * gT i c1) * (∑ j : Fin rU, fU j a2 * gU j c2) := by
          rw [h1, h2, hT a1 c1, hU a2 c2]
    _ = ∑ i : Fin rT, ∑ j : Fin rU, (fT i a1 * gT i c1) * (fU j a2 * gU j c2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ p : Fin rT × Fin rU, (fT p.1 a1 * fU p.2 a2) * (gT p.1 c1 * gU p.2 c2) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k : Fin (rT * rU),
          (fT (finProdFinEquiv.symm k).1 a1 * fU (finProdFinEquiv.symm k).2 a2) *
          (gT (finProdFinEquiv.symm k).1 c1 * gU (finProdFinEquiv.symm k).2 c2) :=
          (Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)).symm

lemma c76_hasCutRank_tensorPow {d : Fin 4 → ℕ} {T : Tensor 4 d} {L : Finset (Fin 4)} {r : ℕ}
    (hT : HasCutRank T L r) :
    ∀ n : ℕ, HasCutRank (tensorPow4 T n) L (r ^ n)
  | 0 => c74_hasCutRank_tensorPow_W4 L 0
  | n + 1 => by
      rw [pow_succ]
      exact c76_hasCutRank_tensorProd (c76_hasCutRank_tensorPow hT n) hT

lemma c76_cutEntropy_le_log_of_hasCutRank {d : Fin 4 → ℕ} {F : Tensor 4 d}
    {L : Finset (Fin 4)} {r : ℕ}
    (hF : F ≠ 0) (hr : 1 ≤ r) (hR : HasCutRank F L r) :
    cutEntropy F L ≤ Real.log (r : ℝ) / Real.log 2 := by
  let α := (s : L) → Fin (d s.1)
  let β := (s : {s // s ∉ L}) → Fin (d s.1)
  let ρ : Matrix α α ℂ := reducedDensityMatrix F L
  have hρ : ρ.IsHermitian := reducedDensityMatrix_isHermitian F L
  let M : Matrix α β ℂ := fun a b => normalizeTensor F (combineIdx L a b)
  have hρ_eq : ρ = M * M.conjTranspose := by
    ext a₁ a₂
    rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply]
    rfl
  let U : Matrix α α ℂ := fun a i => (hρ.eigenvectorBasis i : α → ℂ) a
  have hU_orth : U.conjTranspose * U = 1 := by
    ext i j
    have hij := orthonormal_iff_ite.mp hρ.eigenvectorBasis.orthonormal i j
    rw [PiLp.inner_apply] at hij
    rw [Matrix.mul_apply, Matrix.one_apply, ← hij]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_apply, RCLike.inner_apply, starRingEnd_apply]
    dsimp only [U]
    ring
  have hU_right : U * U.conjTranspose = 1 := by
    have hdet : U.conjTranspose.det * U.det = 1 := by
      rw [← Matrix.det_mul, hU_orth, Matrix.det_one]
    have hunit_det : IsUnit U.det :=
      ⟨⟨U.det, U.conjTranspose.det, by rw [mul_comm]; exact hdet, hdet⟩, rfl⟩
    rcases (Matrix.isUnit_iff_isUnit_det U).mpr hunit_det with ⟨u, hu⟩
    have huv : U * (u⁻¹ : (Matrix α α ℂ)ˣ) = 1 := by
      rw [← hu]; exact u.mul_inv
    have hinv : U.conjTranspose = (u⁻¹ : (Matrix α α ℂ)ˣ) := by
      calc U.conjTranspose = U.conjTranspose * 1 := (Matrix.mul_one _).symm
        _ = U.conjTranspose * (U * (u⁻¹ : (Matrix α α ℂ)ˣ)) := by rw [huv]
        _ = (U.conjTranspose * U) * (u⁻¹ : (Matrix α α ℂ)ˣ) := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * (u⁻¹ : (Matrix α α ℂ)ˣ) := by rw [hU_orth]
        _ = (u⁻¹ : (Matrix α α ℂ)ˣ) := Matrix.one_mul _
    rw [hinv, huv]
  have hρU : ρ * U = U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) := by
    ext a i
    have heig := congrFun (hρ.mulVec_eigenvectorBasis i) a
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    change Matrix.mulVec ρ (⇑(hρ.eigenvectorBasis i)) a = U a i * (hρ.eigenvalues i : ℂ)
    rw [heig]
    simp only [Pi.smul_apply, Complex.real_smul, U]
    ring
  have hp0 : ∀ i : α, 0 ≤ hρ.eigenvalues i := by
    intro i
    have h1 : (U.conjTranspose * ρ * U) i i = (hρ.eigenvalues i : ℂ) := by
      rw [Matrix.mul_assoc, hρU, ← Matrix.mul_assoc, hU_orth, one_mul, Matrix.diagonal_apply_eq]
    have h2 : (U.conjTranspose * ρ * U) i i =
        ∑ b : β, (Complex.normSq ((M.conjTranspose * U) b i) : ℂ) := by
      have hfac : U.conjTranspose * ρ * U =
          (M.conjTranspose * U).conjTranspose * (M.conjTranspose * U) := by
        rw [hρ_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [hfac]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hre : hρ.eigenvalues i = ∑ b : β, Complex.normSq ((M.conjTranspose * U) b i) := by
      have := congrArg Complex.re (h1.symm.trans h2)
      simpa only [Complex.ofReal_re, Complex.re_sum] using this
    rw [hre]
    exact Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _
  have hp1 : ∑ i : α, hρ.eigenvalues i = 1 := by
    have htr_eig : ρ.trace = ∑ i : α, (hρ.eigenvalues i : ℂ) := by
      have hspec : ρ = U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * U.conjTranspose := by
        rw [← hρU, Matrix.mul_assoc, hU_right, Matrix.mul_one]
      calc ρ.trace
          = (U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * U.conjTranspose).trace :=
              congrArg Matrix.trace hspec
        _ = (U.conjTranspose * U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))).trace :=
              Matrix.trace_mul_cycle U _ U.conjTranspose
        _ = (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))).trace := by rw [hU_orth, one_mul]
        _ = ∑ i : α, (hρ.eigenvalues i : ℂ) := Matrix.trace_diagonal _
    have htr_one : ρ.trace = 1 := by
      have hns : 0 < tensorNormSq F := c74_tensorNormSq_pos hF
      have hns_ne : tensorNormSq F ≠ 0 := ne_of_gt hns
      let e : α × β ≃ (∀ s : Fin 4, Fin (d s)) :=
        { toFun := fun p => combineIdx L p.1 p.2
          invFun := fun x => (fun s => x s.1, fun s => x s.1)
          left_inv := fun p => Prod.ext
            (funext fun s => by simp only [combineIdx, s.2, ↓reduceDIte])
            (funext fun s => by simp only [combineIdx, s.2, ↓reduceDIte])
          right_inv := fun x => by
            funext s; simp only [combineIdx]; split_ifs <;> rfl }
      have hsum_norm : ∑ a : α, ∑ b : β, ‖F (combineIdx L a b)‖ ^ 2 = tensorNormSq F := by
        rw [← Fintype.sum_prod_type (fun p : α × β => ‖F (combineIdx L p.1 p.2)‖ ^ 2)]
        exact Fintype.sum_equiv e _ (fun x => ‖F x‖ ^ 2) (fun _ => rfl)
      have htr_re : ρ.trace =
          ((∑ a : α, ∑ b : β, ‖F (combineIdx L a b)‖ ^ 2 / tensorNormSq F : ℝ) : ℂ) := by
        simp only [ρ, Matrix.trace, Matrix.diag, reducedDensityMatrix, normalizeTensor,
          Complex.ofReal_sum, Complex.ofReal_div]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
          Complex.mul_conj', ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hns),
          Complex.ofReal_pow]
      have hdiv : (∑ a : α, ∑ b : β, ‖F (combineIdx L a b)‖ ^ 2 / tensorNormSq F) =
          (∑ a : α, ∑ b : β, ‖F (combineIdx L a b)‖ ^ 2) / tensorNormSq F := by
        simp only [← Finset.sum_div]
      rw [htr_re, hdiv, hsum_norm, div_self hns_ne, Complex.ofReal_one]
    have hC : (∑ i : α, (hρ.eigenvalues i : ℂ)) = (1 : ℂ) := htr_eig.symm.trans htr_one
    exact Complex.ofReal_inj.mp (by rw [Complex.ofReal_sum, hC, Complex.ofReal_one])
  have hcard : (Finset.univ.filter (fun i : α => hρ.eigenvalues i ≠ 0)).card ≤ r := by
    rcases hR with ⟨f, g, hfg⟩
    let c : ℂ := ((Real.sqrt (tensorNormSq F) : ℂ))⁻¹
    let A : Matrix α (Fin r) ℂ := fun a k => c * f k a
    let B : Matrix (Fin r) β ℂ := fun k b => g k b
    have hM : M = A * B := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [M, A, B, normalizeTensor, hfg, div_eq_inv_mul, c, Finset.mul_sum, mul_assoc]
    have hρ_fac : ρ = A * (B * M.conjTranspose) := by
      rw [hρ_eq, hM, Matrix.mul_assoc]
    let W : Submodule ℂ (α → ℂ) := LinearMap.range A.mulVecLin
    have hW_dim : Module.finrank ℂ W ≤ r :=
      (LinearMap.finrank_range_le A.mulVecLin).trans (le_of_eq (Module.finrank_fin_fun ℂ))
    let S : Finset α := Finset.univ.filter (fun i : α => hρ.eigenvalues i ≠ 0)
    have hmem : ∀ i : S, (fun a : α => U a i.1) ∈ W := by
      intro i
      have hne : (hρ.eigenvalues i.1 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp i.2).2
      have heig : Matrix.mulVec ρ (fun a => U a i.1) =
          (hρ.eigenvalues i.1 : ℂ) • (fun a => U a i.1) := by
        funext a
        have h := congrFun (congrFun hρU a) i.1
        rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
        change ∑ x, ρ a x * U x i.1 = (hρ.eigenvalues i.1 : ℂ) * U a i.1
        rw [h, mul_comm]
      refine ⟨(hρ.eigenvalues i.1 : ℂ)⁻¹ •
          Matrix.mulVec (B * M.conjTranspose) (fun a => U a i.1), ?_⟩
      change Matrix.mulVec A ((hρ.eigenvalues i.1 : ℂ)⁻¹ •
          Matrix.mulVec (B * M.conjTranspose) (fun a => U a i.1)) = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hρ_fac, heig, smul_smul,
        inv_mul_cancel₀ hne, one_smul]
    let wvec : S → W := fun i => ⟨fun a => U a i.1, hmem i⟩
    have hli_fn : LinearIndependent ℂ (fun i : S => (fun a : α => U a i.1)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have h0 : ∑ a : α, star (U a j.1) * (∑ i : S, g i • (fun a => U a i.1)) a = 0 := by
        simp only [hg, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      have h1 : ∑ a : α, star (U a j.1) * (∑ i : S, g i • (fun a => U a i.1)) a = g j := by
        calc ∑ a : α, star (U a j.1) * (∑ i : S, g i • (fun a => U a i.1)) a
            = ∑ a : α, ∑ i : S, star (U a j.1) * (g i * U a i.1) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Pi.smul_apply, smul_eq_mul]
          _ = ∑ i : S, ∑ a : α, star (U a j.1) * (g i * U a i.1) := Finset.sum_comm
          _ = ∑ i : S, g i * (∑ a : α, star (U a j.1) * U a i.1) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ i : S, g i * (if j.1 = i.1 then (1 : ℂ) else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have hij : (U.conjTranspose * U) j.1 i.1 = (1 : Matrix α α ℂ) j.1 i.1 :=
                  congrFun (congrFun hU_orth j.1) i.1
                rw [Matrix.mul_apply, Matrix.one_apply] at hij
                simp_rw [Matrix.conjTranspose_apply] at hij
                rw [hij]
          _ = g j := by
                rw [Finset.sum_eq_single j]
                · simp only [↓reduceIte, mul_one]
                · intro i _ hij
                  have hne : j.1 ≠ i.1 := fun h => hij (Subtype.ext h.symm)
                  simp only [hne, ↓reduceIte, mul_zero]
                · intro hj; exact absurd (Finset.mem_univ j) hj
      exact h1.symm.trans h0
    have hli_W : LinearIndependent ℂ wvec := LinearIndependent.of_comp W.subtype hli_fn
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Module.finrank ℂ W := hli_W.fintype_card_le_finrank
      _ ≤ r := hW_dim
  exact c75_shannon_le_log_support hρ.eigenvalues hp0 hp1 hr hcard

def c76_prodPowWt (dU : Fin 4 → ℕ) (s : Fin 4) :
    ∀ (n : ℕ), Fin (powDim4 (fun t => 2 * dU t) n s) → ℕ
  | 0, _ => 0
  | n + 1, idx =>
      c76_prodPowWt dU s n (finProdFinEquiv.symm idx).1 +
      (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1.val

lemma c76_prodPowWt_le (dU : Fin 4 → ℕ) (s : Fin 4) :
    ∀ (n : ℕ) (idx : Fin (powDim4 (fun t => 2 * dU t) n s)),
      c76_prodPowWt dU s n idx ≤ n
  | 0, _ => le_rfl
  | n + 1, idx => by
      have ih := c76_prodPowWt_le dU s n (finProdFinEquiv.symm idx).1
      have h2 := (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1.isLt
      change c76_prodPowWt dU s n (finProdFinEquiv.symm idx).1 +
        (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1.val ≤ n + 1
      omega

lemma c76_W4_prod_pow_support {dU : Fin 4 → ℕ} (U : Tensor 4 dU) :
    ∀ (n : ℕ) (idx : ∀ s : Fin 4, Fin (powDim4 (fun t => 2 * dU t) n s)),
      tensorPow4 (tensorProd W4 U) n idx ≠ 0 →
      ∑ s : Fin 4, c76_prodPowWt dU s n (idx s) = n
  | 0, _, _ => by
      simp only [c76_prodPowWt, Finset.sum_const_zero]
  | n + 1, idx, hne => by
      have hmul : tensorPow4 (tensorProd W4 U) n (fun s => (finProdFinEquiv.symm (idx s)).1) *
          (W4 (fun s => (finProdFinEquiv.symm (finProdFinEquiv.symm (idx s)).2).1) *
           U (fun s => (finProdFinEquiv.symm (finProdFinEquiv.symm (idx s)).2).2)) ≠ 0 := hne
      have h1 : tensorPow4 (tensorProd W4 U) n (fun s => (finProdFinEquiv.symm (idx s)).1) ≠ 0 :=
        left_ne_zero_of_mul hmul
      have h2 : W4 (fun s => (finProdFinEquiv.symm (finProdFinEquiv.symm (idx s)).2).1) ≠ 0 :=
        left_ne_zero_of_mul (right_ne_zero_of_mul hmul)
      have ih := c76_W4_prod_pow_support U n (fun s => (finProdFinEquiv.symm (idx s)).1) h1
      have hw4 : ∑ s : Fin 4, (finProdFinEquiv.symm (finProdFinEquiv.symm (idx s)).2).1.val = 1 := by
        unfold W4 at h2
        by_contra hne1
        rw [Fin.sum_univ_four] at hne1
        exact h2 (by simp only [hne1, ↓reduceIte])
      have hsum : ∑ s : Fin 4, c76_prodPowWt dU s (n + 1) (idx s) =
          (∑ s : Fin 4, c76_prodPowWt dU s n (finProdFinEquiv.symm (idx s)).1) +
          (∑ s : Fin 4, (finProdFinEquiv.symm (finProdFinEquiv.symm (idx s)).2).1.val) := by
        rw [← Finset.sum_add_distrib]
        rfl
      rw [hsum, ih, hw4]

lemma c76_card_prodPowWt (dU : Fin 4 → ℕ) (s : Fin 4) :
    ∀ (n k : ℕ),
      (Finset.univ.filter (fun idx : Fin (powDim4 (fun t => 2 * dU t) n s) =>
        c76_prodPowWt dU s n idx = k)).card = Nat.choose n k * (dU s) ^ n
  | 0, k => by
      cases k with
      | zero =>
          have h : Finset.univ.filter (fun idx : Fin (powDim4 (fun t => 2 * dU t) 0 s) =>
              c76_prodPowWt dU s 0 idx = 0) = Finset.univ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; rfl
          rw [h, Finset.card_univ, Fintype.card_fin]
          rfl
      | succ k =>
          have h : Finset.univ.filter (fun idx : Fin (powDim4 (fun t => 2 * dU t) 0 s) =>
              c76_prodPowWt dU s 0 idx = k + 1) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; exact Nat.zero_ne_add_one k
          rw [h, Finset.card_empty, Nat.choose_zero_succ, zero_mul]
  | n + 1, k => by
      let e : Fin (powDim4 (fun t => 2 * dU t) (n + 1) s) ≃
          Fin (powDim4 (fun t => 2 * dU t) n s) × (Fin 2 × Fin (dU s)) :=
        finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
      have hcard :
          (Finset.univ.filter (fun idx : Fin (powDim4 (fun t => 2 * dU t) (n + 1) s) =>
            c76_prodPowWt dU s (n + 1) idx = k)).card =
          (Finset.univ.filter (fun p : Fin (powDim4 (fun t => 2 * dU t) n s) × (Fin 2 × Fin (dU s)) =>
            c76_prodPowWt dU s n p.1 + p.2.1.val = k)).card := by
        refine Finset.card_bij (fun idx _ => e idx) ?_ ?_ ?_
        · intro idx hidx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
          exact hidx
        · intro a _ b _ hab; exact e.injective hab
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          have he : e (e.symm p) = p := e.apply_symm_apply p
          change c76_prodPowWt dU s n (e (e.symm p)).1 + (e (e.symm p)).2.1.val = k
          rw [he]; exact hp
      rw [hcard]
      cases k with
      | zero =>
          have hset :
              Finset.univ.filter (fun p : Fin (powDim4 (fun t => 2 * dU t) n s) × (Fin 2 × Fin (dU s)) =>
                c76_prodPowWt dU s n p.1 + p.2.1.val = 0) =
              (Finset.univ.filter (fun a : Fin (powDim4 (fun t => 2 * dU t) n s) =>
                c76_prodPowWt dU s n a = 0)) ×ˢ
                (({(0 : Fin 2)} : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin (dU s)))) := by
            ext ⟨a, b, u⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
              Finset.mem_singleton, and_true, Nat.add_eq_zero_iff, Fin.ext_iff, Fin.val_zero]
          rw [hset, Finset.card_product, Finset.card_product, Finset.card_singleton,
            Finset.card_univ, Fintype.card_fin, one_mul, c76_card_prodPowWt dU s n 0]
          simp only [Nat.choose_zero_right, one_mul, pow_succ]
      | succ k =>
          let S0 := (Finset.univ.filter (fun a : Fin (powDim4 (fun t => 2 * dU t) n s) =>
              c76_prodPowWt dU s n a = k + 1)) ×ˢ
              (({(0 : Fin 2)} : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin (dU s))))
          let S1 := (Finset.univ.filter (fun a : Fin (powDim4 (fun t => 2 * dU t) n s) =>
              c76_prodPowWt dU s n a = k)) ×ˢ
              (({(1 : Fin 2)} : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin (dU s))))
          have hdisj : Disjoint S0 S1 := by
            rw [Finset.disjoint_left]
            intro ⟨a, b, u⟩ h0 h1
            simp only [S0, S1, Finset.mem_product, Finset.mem_singleton] at h0 h1
            have : (0 : Fin 2) = 1 := h0.2.1.symm.trans h1.2.1
            exact absurd this (by decide)
          have hset :
              Finset.univ.filter (fun p : Fin (powDim4 (fun t => 2 * dU t) n s) × (Fin 2 × Fin (dU s)) =>
                c76_prodPowWt dU s n p.1 + p.2.1.val = k + 1) = S0 ∪ S1 := by
            ext ⟨a, b, u⟩
            simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_product, Finset.mem_singleton, and_true]
            fin_cases b
            · simp only [Fin.zero_eta, add_zero, Fin.isValue, zero_ne_one, and_false, or_false,
                and_true]
            · simp only [Fin.mk_one, Nat.add_right_cancel_iff, Fin.isValue,
                one_ne_zero, and_false, false_or, and_true]
          rw [hset, Finset.card_union_of_disjoint hdisj]
          simp only [S0, S1, Finset.card_product, Finset.card_singleton, Finset.card_univ,
            Fintype.card_fin, one_mul, c76_card_prodPowWt dU s n (k + 1),
            c76_card_prodPowWt dU s n k]
          rw [Nat.choose_succ_succ, pow_succ]
          ring

lemma c76_W4_prod_pow_site_entropy_sum_le {dU : Fin 4 → ℕ} (U : Tensor 4 dU) (hU : U ≠ 0)
    (n : ℕ)
    (A : (s : Fin 4) → Matrix (Fin (powDim4 (fun t => 2 * dU t) n s))
      (Fin (powDim4 (fun t => 2 * dU t) n s)) ℂ)
    (hA : localInvertible A) :
    ∑ s : Fin 4, cutEntropy (localFilterAct A (tensorPow4 (tensorProd W4 U) n)) {s} ≤
      (n : ℝ) * (8 - 3 * (Real.log 3 / Real.log 2) +
        ∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
      4 * (Real.log ((n : ℝ) + 1) / Real.log 2) := by
  let dim := powDim4 (fun t => 2 * dU t) n
  let T : Tensor 4 dim := tensorPow4 (tensorProd W4 U) n
  have hT : T ≠ 0 := c75_tensorPow_ne_zero (c75_tensorProd_ne_zero c75_W4_ne_zero hU) n
  let w : (s : Fin 4) → Fin (dim s) → Fin (n + 1) :=
    fun s i => ⟨c76_prodPowWt dU s n i, Nat.lt_succ_of_le (c76_prodPowWt_le dU s n i)⟩
  have hsupp : ∀ x, T x ≠ 0 → ∑ s : Fin 4, (w s (x s)).1 ≤ n :=
    fun x hx => le_of_eq (c76_W4_prod_pow_support U n x hx)
  obtain ⟨V, blk, hV, hblk_card, hblk_supp⟩ :=
    c73_unitary_conj_filter_support_sum_le T A (c64_isUnit_det_of_localInvertible A hA) w hsupp
  let F : Tensor 4 dim := localFilterAct (fun s => (V s).conjTranspose * A s) T
  have hV_dag_unit : ∀ s, (V s).conjTranspose * ((V s).conjTranspose).conjTranspose = 1 ∧
      ((V s).conjTranspose).conjTranspose * (V s).conjTranspose = 1 := by
    intro s; rw [Matrix.conjTranspose_conjTranspose]; exact hV s
  have hF_eq : F = localFilterAct (fun s => (V s).conjTranspose) (localFilterAct A T) :=
    c64_localFilterAct_mul (fun s => (V s).conjTranspose) A T
  have hAT_ne : localFilterAct A T ≠ 0 :=
    c64_localFilterAct_ne_zero_of_localInvertible A hA hT
  have hV_dag_inv : localInvertible (fun s => (V s).conjTranspose) :=
    fun s => ⟨⟨(V s).conjTranspose, V s, (hV s).1, (hV s).2⟩, rfl⟩
  have hF_ne : F ≠ 0 := by
    rw [hF_eq]; exact c64_localFilterAct_ne_zero_of_localInvertible _ hV_dag_inv hAT_ne
  have hcut_eq : ∀ s : Fin 4, cutEntropy (localFilterAct A T) {s} = cutEntropy F {s} := by
    intro s
    rw [hF_eq, c37_cutEntropy_localFilterAct_unitary _ hV_dag_unit]
  let P : (∀ t : Fin 4, Fin (dim t)) → ℝ := fun x => Complex.normSq (F x) / tensorNormSq F
  have hns : 0 < tensorNormSq F := c74_tensorNormSq_pos hF_ne
  have hP0 : ∀ x, 0 ≤ P x := fun x => div_nonneg (Complex.normSq_nonneg _) (le_of_lt hns)
  have hP1 : ∑ x, P x = 1 := by
    simp only [P, ← Finset.sum_div]
    have hsum : ∑ x, Complex.normSq (F x) = tensorNormSq F := by
      simp only [tensorNormSq, Complex.normSq_eq_norm_sq]
    rw [hsum, div_self (ne_of_gt hns)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let β : ℝ := Real.log 3 / Real.log 2
  have hsite : ∀ s : Fin 4,
      cutEntropy F {s} ≤
        Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 +
        ((n : ℝ) * (Real.log ((4 : ℝ) / 3) / Real.log 2) +
          (n : ℝ) * (Real.log (dU s : ℝ) / Real.log 2)) +
        β * ∑ x, P x * ((blk s (x s)).1 : ℝ) := by
    intro s
    let ps : Fin (dim s) → ℝ :=
      fun i => ∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (dim t) => x s = i), P x
    have hps0 : ∀ i, 0 ≤ ps i := fun i => Finset.sum_nonneg (fun x _ => hP0 x)
    have hps1 : ∑ i : Fin (dim s), ps i = 1 := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (∀ t : Fin 4, Fin (dim t))))
        (t := (Finset.univ : Finset (Fin (dim s))))
        (g := fun x => x s) (fun _ _ => Finset.mem_univ _) P
      rw [hfib, hP1]
    have hcard : ∀ j : Fin (n + 1),
        ((Finset.univ.filter (fun a : Fin (dim s) => blk s a = j)).card : ℝ) ≤
          (2 : ℝ) ^ (((n : ℝ) * (Real.log ((4 : ℝ) / 3) / Real.log 2) +
            (n : ℝ) * (Real.log (dU s : ℝ) / Real.log 2)) + β * (j.1 : ℝ)) := by
      intro j
      have h1 : (Finset.univ.filter (fun a : Fin (dim s) => blk s a = j)).card ≤
          Nat.choose n j.1 * (dU s) ^ n := by
        have hle := hblk_card s j
        have heq : (Finset.univ.filter (fun x : Fin (dim s) => w s x = j)) =
            (Finset.univ.filter (fun x : Fin (dim s) => c76_prodPowWt dU s n x = j.1)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w, Fin.ext_iff]
        rw [heq, c76_card_prodPowWt dU s n j.1] at hle
        exact hle
      have hd_pos : (0 : ℝ) < (dU s : ℝ) := Nat.cast_pos.mpr (c75_dim_pos_of_ne_zero hU s)
      have h2d : ((dU s : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) * (Real.log (dU s : ℝ) / Real.log 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hmul : Real.log 2 * ((n : ℝ) * (Real.log (dU s : ℝ) / Real.log 2)) =
            Real.log (dU s : ℝ) * (n : ℝ) := by
          have hdiv : (Real.log (dU s : ℝ) / Real.log 2) * Real.log 2 = Real.log (dU s : ℝ) :=
            div_mul_cancel₀ _ (ne_of_gt hlog2)
          calc Real.log 2 * ((n : ℝ) * (Real.log (dU s : ℝ) / Real.log 2))
              = (n : ℝ) * ((Real.log (dU s : ℝ) / Real.log 2) * Real.log 2) := by ring
            _ = (n : ℝ) * Real.log (dU s : ℝ) := by rw [hdiv]
            _ = Real.log (dU s : ℝ) * (n : ℝ) := by ring
        rw [hmul, ← Real.rpow_def_of_pos hd_pos, Real.rpow_natCast]
      have hchoose := c73_W4_bucket_rpow_le n j.1 (Nat.lt_succ_iff.mp j.isLt)
      calc ((Finset.univ.filter (fun a : Fin (dim s) => blk s a = j)).card : ℝ)
          ≤ ((Nat.choose n j.1 * (dU s) ^ n : ℕ) : ℝ) := Nat.cast_le.mpr h1
        _ = (Nat.choose n j.1 : ℝ) * ((dU s : ℝ) ^ n) := by push_cast; rfl
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (Real.log ((4 : ℝ) / 3) / Real.log 2) + β * (j.1 : ℝ)) *
              (2 : ℝ) ^ ((n : ℝ) * (Real.log (dU s : ℝ) / Real.log 2)) := by
            rw [← h2d]
            exact mul_le_mul_of_nonneg_right hchoose (pow_nonneg (le_of_lt hd_pos) n)
        _ = (2 : ℝ) ^ (((n : ℝ) * (Real.log ((4 : ℝ) / 3) / Real.log 2) +
              (n : ℝ) * (Real.log (dU s : ℝ) / Real.log 2)) + β * (j.1 : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
    have hsh := c73_shannon_le_of_bucket_card (Nat.succ_pos n) ps hps0 hps1 (blk s)
      ((n : ℝ) * (Real.log ((4 : ℝ) / 3) / Real.log 2) +
        (n : ℝ) * (Real.log (dU s : ℝ) / Real.log 2)) β hcard
    have hexp : ∑ i : Fin (dim s), ps i * ((blk s i).1 : ℝ) =
        ∑ x, P x * ((blk s (x s)).1 : ℝ) := by
      have h1 : ∀ i : Fin (dim s),
          ps i * ((blk s i).1 : ℝ) =
          ∑ x ∈ Finset.univ.filter (fun x : ∀ t : Fin 4, Fin (dim t) => x s = i),
            P x * ((blk s (x s)).1 : ℝ) := by
        intro i
        dsimp only [ps]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      simp_rw [h1]
      exact Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (∀ t : Fin 4, Fin (dim t))))
        (t := (Finset.univ : Finset (Fin (dim s))))
        (g := fun x => x s) (fun _ _ => Finset.mem_univ _)
        (fun x => P x * ((blk s (x s)).1 : ℝ))
    rw [hexp] at hsh
    exact (c74_site_cutEntropy_le_marginal_shannon F hF_ne s).trans hsh
  have hsum_blk : ∑ s : Fin 4, ∑ x, P x * ((blk s (x s)).1 : ℝ) ≤ (n : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ x, ∑ s : Fin 4, P x * ((blk s (x s)).1 : ℝ)
        = ∑ x, P x * ∑ s : Fin 4, ((blk s (x s)).1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ x, P x * (n : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hFx : F x = 0
          · have hPx : P x = 0 := by simp only [P, hFx, Complex.normSq_zero, zero_div]
            rw [hPx, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (hP0 x)
            have hle := hblk_supp x hFx
            rw [← Nat.cast_sum]
            exact Nat.cast_le.mpr hle
      _ = (n : ℝ) := by rw [← Finset.sum_mul, hP1, one_mul]
  have hβ_nn : 0 ≤ β := div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt hlog2)
  have halg : 4 * (Real.log ((4 : ℝ) / 3) / Real.log 2) + β =
      8 - 3 * (Real.log 3 / Real.log 2) := by
    have h43 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; push_cast; ring
    have h2 : Real.log 2 / Real.log 2 = 1 := div_self (ne_of_gt hlog2)
    simp only [β, h43, sub_div, mul_div_assoc, h2]
    ring
  calc ∑ s : Fin 4, cutEntropy (localFilterAct A T) {s}
      = ∑ s : Fin 4, cutEntropy F {s} := Finset.sum_congr rfl fun s _ => hcut_eq s
    _ ≤ ∑ s : Fin 4, (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 +
          ((n : ℝ) * (Real.log ((4 : ℝ) / 3) / Real.log 2) +
            (n : ℝ) * (Real.log (dU s : ℝ) / Real.log 2)) +
          β * ∑ x, P x * ((blk s (x s)).1 : ℝ)) := Finset.sum_le_sum fun s _ => hsite s
    _ = 4 * (Real.log ((n : ℝ) + 1) / Real.log 2) +
          (n : ℝ) * (4 * (Real.log ((4 : ℝ) / 3) / Real.log 2)) +
          (n : ℝ) * (∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
          β * (∑ s : Fin 4, ∑ x, P x * ((blk s (x s)).1 : ℝ)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ 4 * (Real.log ((n : ℝ) + 1) / Real.log 2) +
          (n : ℝ) * (4 * (Real.log ((4 : ℝ) / 3) / Real.log 2)) +
          (n : ℝ) * (∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
          β * (n : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hsum_blk hβ_nn]
    _ = (n : ℝ) * (8 - 3 * (Real.log 3 / Real.log 2) +
          ∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
        4 * (Real.log ((n : ℝ) + 1) / Real.log 2) := by
        rw [← halg]; ring

theorem c76_regSquareCroftonPrice_W4_tensorProd_le {dU : Fin 4 → ℕ}
    (U : Tensor 4 dU) (hU : U ≠ 0) {r01 r12 : ℕ} (hr01 : 1 ≤ r01) (hr12 : 1 ≤ r12)
    (h01 : HasCutRank U {0, 1} r01) (h12 : HasCutRank U {1, 2} r12) :
    qte_regSquareCroftonPrice (tensorProd W4 U) ≤
      qte_regSquareCroftonPrice W4 +
      (1 - Real.sqrt 2 / 2) * (∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
      (Real.sqrt 2 - 1) * (Real.log (r01 : ℝ) / Real.log 2 + Real.log (r12 : ℝ) / Real.log 2) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by nlinarith
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine c64_regPrice_le_of_log_const_bound (tensorProd W4 U)
    (c75_tensorProd_ne_zero c75_W4_ne_zero hU)
    (qte_regSquareCroftonPrice W4 +
      (1 - Real.sqrt 2 / 2) * (∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
      (Real.sqrt 2 - 1) * (Real.log (r01 : ℝ) / Real.log 2 + Real.log (r12 : ℝ) / Real.log 2))
    ((1 - Real.sqrt 2 / 2) * 4) 0 (by linarith) le_rfl ?_
  intro n _hn
  refine c64_squareCroftonPrice_le_of_invertible (tensorPow4 (tensorProd W4 U) n) _ ?_
  intro A hA
  let F := localFilterAct A (tensorPow4 (tensorProd W4 U) n)
  have hF : F ≠ 0 := c64_localFilterAct_ne_zero_of_localInvertible A hA
    (c75_tensorPow_ne_zero (c75_tensorProd_ne_zero c75_W4_ne_zero hU) n)
  have h_sites : cutEntropy F {0} + cutEntropy F {1} + cutEntropy F {2} + cutEntropy F {3} ≤
      (n : ℝ) * (8 - 3 * (Real.log 3 / Real.log 2) +
        ∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
      4 * (Real.log ((n : ℝ) + 1) / Real.log 2) := by
    have hs := c76_W4_prod_pow_site_entropy_sum_le U hU n A hA
    rw [Fin.sum_univ_four] at hs
    exact hs
  have h2div : Real.log 2 / Real.log 2 = 1 := div_self (ne_of_gt hlog2)
  have h_01 : cutEntropy F {0, 1} ≤ (n : ℝ) * (1 + Real.log (r01 : ℝ) / Real.log 2) := by
    have hR := c74_hasCutRank_localFilterAct A
      (c76_hasCutRank_tensorPow (c76_hasCutRank_tensorProd (c74_hasCutRank_W4 {0, 1}) h01) n)
    have hle := c76_cutEntropy_le_log_of_hasCutRank hF (Nat.one_le_pow n (2 * r01) (by omega)) hR
    have hr01_pos : (0 : ℝ) < (r01 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_eq : Real.log (((2 * r01) ^ n : ℕ) : ℝ) / Real.log 2 =
        (n : ℝ) * (1 + Real.log (r01 : ℝ) / Real.log 2) := by
      push_cast
      rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hr01_pos),
        mul_div_assoc, add_div, h2div]
    exact hle.trans (le_of_eq hlog_eq)
  have h_12 : cutEntropy F {1, 2} ≤ (n : ℝ) * (1 + Real.log (r12 : ℝ) / Real.log 2) := by
    have hR := c74_hasCutRank_localFilterAct A
      (c76_hasCutRank_tensorPow (c76_hasCutRank_tensorProd (c74_hasCutRank_W4 {1, 2}) h12) n)
    have hle := c76_cutEntropy_le_log_of_hasCutRank hF (Nat.one_le_pow n (2 * r12) (by omega)) hR
    have hr12_pos : (0 : ℝ) < (r12 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_eq : Real.log (((2 * r12) ^ n : ℕ) : ℝ) / Real.log 2 =
        (n : ℝ) * (1 + Real.log (r12 : ℝ) / Real.log 2) := by
      push_cast
      rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hr12_pos),
        mul_div_assoc, add_div, h2div]
    exact hle.trans (le_of_eq hlog_eq)
  have hcomb :
      (1 - Real.sqrt 2 / 2) *
        (cutEntropy F {0} + cutEntropy F {1} + cutEntropy F {2} + cutEntropy F {3}) +
      (Real.sqrt 2 - 1) * (cutEntropy F {0, 1} + cutEntropy F {1, 2}) ≤
      (n : ℝ) * (qte_regSquareCroftonPrice W4 +
        (1 - Real.sqrt 2 / 2) * (∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
        (Real.sqrt 2 - 1) * (Real.log (r01 : ℝ) / Real.log 2 + Real.log (r12 : ℝ) / Real.log 2)) +
      ((1 - Real.sqrt 2 / 2) * 4) * (Real.log ((n : ℝ) + 1) / Real.log 2) + 0 := by
    have h1 := mul_le_mul_of_nonneg_left h_sites hw1
    have h2 := mul_le_mul_of_nonneg_left (add_le_add h_01 h_12) hw2
    have h3 : (1 - Real.sqrt 2 / 2) *
          ((n : ℝ) * (8 - 3 * (Real.log 3 / Real.log 2) +
            ∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
            4 * (Real.log ((n : ℝ) + 1) / Real.log 2)) +
        (Real.sqrt 2 - 1) * ((n : ℝ) * (1 + Real.log (r01 : ℝ) / Real.log 2) +
            (n : ℝ) * (1 + Real.log (r12 : ℝ) / Real.log 2)) =
        (n : ℝ) * (qte_regSquareCroftonPrice W4 +
          (1 - Real.sqrt 2 / 2) * (∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
          (Real.sqrt 2 - 1) * (Real.log (r01 : ℝ) / Real.log 2 + Real.log (r12 : ℝ) / Real.log 2)) +
        ((1 - Real.sqrt 2 / 2) * 4) * (Real.log ((n : ℝ) + 1) / Real.log 2) + 0 := by
      rw [c74_regSquareCroftonPrice_W4_eq]; ring
    linarith
  have hsq : squareCroftonEntropy F =
      (1 - Real.sqrt 2 / 2) *
        (cutEntropy F {0} + cutEntropy F {1} + cutEntropy F {2} + cutEntropy F {3}) +
      (Real.sqrt 2 - 1) * (cutEntropy F {0, 1} + cutEntropy F {1, 2}) := by
    unfold squareCroftonEntropy; ring
  rw [hsq]
  exact hcomb

theorem c76_regSquareCroftonPrice_W4_tensorProd_add_of_rank_tight {dU : Fin 4 → ℕ}
    (U : Tensor 4 dU) (hU : U ≠ 0) {r01 r12 : ℕ} (hr01 : 1 ≤ r01) (hr12 : 1 ≤ r12)
    (h01 : HasCutRank U {0, 1} r01) (h12 : HasCutRank U {1, 2} r12)
    (hU_tight : (1 - Real.sqrt 2 / 2) * (∑ s : Fin 4, Real.log (dU s : ℝ) / Real.log 2) +
      (Real.sqrt 2 - 1) * (Real.log (r01 : ℝ) / Real.log 2 + Real.log (r12 : ℝ) / Real.log 2) ≤
      qte_regSquareCroftonPrice U) :
    qte_regSquareCroftonPrice (tensorProd W4 U) =
      qte_regSquareCroftonPrice W4 + qte_regSquareCroftonPrice U := by
  refine le_antisymm ?_ (qte_reg_superadd c75_W4_ne_zero hU)
  have hle := c76_regSquareCroftonPrice_W4_tensorProd_le U hU hr01 hr12 h01 h12
  linarith

end QTE
