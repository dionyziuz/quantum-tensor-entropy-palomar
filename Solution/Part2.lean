module

public import Solution.Part1

@[expose] public section

/-! # Internal Proof Engine — Part 2 of 4 -/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace QTE

lemma c20_trace_sq_site0 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) {0} *
      c14_unnormRDM (localFilterAct B Bmix) {0})).re = c15_N0 u₁ u₂ u₃ := by
  rw [c19_trace_sq_eq_of_submatrix (c20_equiv_single 0) _ (c15_W0 u₁ u₂ u₃)
    (c20_submatrix_site0 B u₁ u₂ u₃ hB0 hB1 hB2 hB3)]
  exact c15_trace_sq_W0 u₁ u₂ u₃

lemma c20_submatrix_site1 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₂ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    (c14_unnormRDM (localFilterAct B Bmix) {1}).submatrix
      (c20_equiv_single 1) (c20_equiv_single 1) =
    B 1 * (c15_W1 u₂ u₃).transpose * (B 1).conjTranspose := by
  ext i₁ j₁
  simp only [Matrix.submatrix_apply, c14_unnormRDM]
  rw [← Equiv.sum_comp c20_compl1]
  simp only [Fintype.sum_prod_type, c20_combine_1, c20_bmix_filter_mk4 B hB0,
    c20_bmixT_mul_star, Finset.sum_add_distrib, c20_sum2_kl_left,
    c20_hB2_sum hB2, c20_hB3_sum hB3]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
  simp only [c15_W1, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    ← c20_sum_blochMat_mul, h2c, Fin.sum_univ_two, h01, h10,
    ite_true, ite_false]
  rw [c20_blochMat_11 u₃]
  ring

lemma c20_trace_sq_site1 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) {1} *
      c14_unnormRDM (localFilterAct B Bmix) {1})).re = c15_N1_site u₁ u₂ u₃ := by
  rw [c19_trace_sq_conj_mul_eq (c20_equiv_single 1) _ (B 1) (c15_W1 u₂ u₃).transpose
    (B 1).conjTranspose (c13_blochMat u₁).transpose
    (c20_submatrix_site1 B u₂ u₃ hB0 hB2 hB3) hB1]
  rw [← Matrix.transpose_mul (c15_W1 u₂ u₃) (c13_blochMat u₁),
    c19_trace_sq_re_transpose, c20_trace_sq_mul_comm]
  exact c15_trace_sq_W1 u₁ u₂ u₃

lemma c20_submatrix_site2 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    (c14_unnormRDM (localFilterAct B Bmix) {2}).submatrix
      (c20_equiv_single 2) (c20_equiv_single 2) =
    B 2 * c15_W2 u₁ u₃ * (B 2).conjTranspose := by
  ext i₂ j₂
  simp only [Matrix.submatrix_apply, c14_unnormRDM]
  rw [← Equiv.sum_comp c20_compl2]
  simp only [Fintype.sum_prod_type, c20_combine_2, c20_bmix_filter_mk4 B hB0,
    c20_bmixT_mul_star, Finset.sum_add_distrib, c20_sum2_kl_mid,
    c20_hB1_sum hB1, c20_hB3_sum hB3]
  have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
  simp only [c15_W2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, h2c, Fin.sum_univ_two]
  rw [c20_blochMat_11 u₁, c20_blochMat_11 u₃]
  ring

lemma c20_trace_sq_site2 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) {2} *
      c14_unnormRDM (localFilterAct B Bmix) {2})).re = c15_N2_site u₁ u₂ u₃ := by
  rw [c19_trace_sq_conj_mul_eq (c20_equiv_single 2) _ (B 2) (c15_W2 u₁ u₃)
    (B 2).conjTranspose (c13_blochMat u₂)
    (c20_submatrix_site2 B u₁ u₃ hB0 hB1 hB3) hB2]
  rw [← pow_two]
  exact c15_trace_sq_W2 u₁ u₂ u₃

lemma c20_submatrix_site3 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂) :
    (c14_unnormRDM (localFilterAct B Bmix) {3}).submatrix
      (c20_equiv_single 3) (c20_equiv_single 3) =
    B 3 * (c15_W3 u₁ u₂).transpose * (B 3).conjTranspose := by
  ext i₃ j₃
  simp only [Matrix.submatrix_apply, c14_unnormRDM]
  rw [← Equiv.sum_comp c20_compl3]
  simp only [Fintype.sum_prod_type, c20_combine_3, c20_bmix_filter_mk4 B hB0,
    c20_bmixT_mul_star, Finset.sum_add_distrib, c20_sum2_kl_right,
    c20_hB1_sum hB1, c20_hB2_sum hB2]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
  simp only [c15_W3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    ← c20_sum_blochMat_mul, h2c, Fin.sum_univ_two, h01, h10,
    ite_true, ite_false]
  rw [c20_blochMat_11 u₁]
  ring

lemma c20_trace_sq_site3 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) {3} *
      c14_unnormRDM (localFilterAct B Bmix) {3})).re = c15_N3_site u₁ u₂ u₃ := by
  rw [c19_trace_sq_conj_mul_eq (c20_equiv_single 3) _ (B 3) (c15_W3 u₁ u₂).transpose
    (B 3).conjTranspose (c13_blochMat u₃).transpose
    (c20_submatrix_site3 B u₁ u₂ hB0 hB1 hB2) hB3]
  rw [← Matrix.transpose_mul (c15_W3 u₁ u₂) (c13_blochMat u₃),
    c19_trace_sq_re_transpose, c20_trace_sq_mul_comm]
  exact c15_trace_sq_W3 u₁ u₂ u₃

lemma c20_bmix_unnormRDM_N1 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) {0} *
      c14_unnormRDM (localFilterAct B Bmix) {0})).re +
    (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) {1} *
      c14_unnormRDM (localFilterAct B Bmix) {1})).re +
    (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) {2} *
      c14_unnormRDM (localFilterAct B Bmix) {2})).re +
    (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) {3} *
      c14_unnormRDM (localFilterAct B Bmix) {3})).re =
    c15_N1 u₁ u₂ u₃ := by
  rw [c20_trace_sq_site0 B u₁ u₂ u₃ hB0 hB1 hB2 hB3,
    c20_trace_sq_site1 B u₁ u₂ u₃ hB0 hB1 hB2 hB3,
    c20_trace_sq_site2 B u₁ u₂ u₃ hB0 hB1 hB2 hB3,
    c20_trace_sq_site3 B u₁ u₂ u₃ hB0 hB1 hB2 hB3]
  rfl

lemma c20_trace_sq_bipartite {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℂ) :
    Matrix.trace ((Matrix.of fun a₁ a₂ => ∑ b, f a₁ b * star (f a₂ b)) *
                  (Matrix.of fun a₁ a₂ => ∑ b, f a₁ b * star (f a₂ b))) =
    Matrix.trace ((Matrix.of fun b₁ b₂ => ∑ a, f a b₁ * star (f a b₂)) *
                  (Matrix.of fun b₁ b₂ => ∑ a, f a b₁ * star (f a b₂))) := by
  change ∑ a₁ : α, ∑ a₂ : α, (∑ b₁ : β, f a₁ b₁ * star (f a₂ b₁)) * (∑ b₂ : β, f a₂ b₂ * star (f a₁ b₂)) =
    ∑ b₁ : β, ∑ b₂ : β, (∑ a₁ : α, f a₁ b₁ * star (f a₁ b₂)) * (∑ a₂ : α, f a₂ b₂ * star (f a₂ b₁))
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
        f a₁ b₁ * star (f a₂ b₁) * (f a₂ b₂ * star (f a₁ b₂))
      = ∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β,
        f a₁ b₁ * star (f a₂ b₁) * (f a₂ b₂ * star (f a₁ b₂)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b₁ : β, ∑ a₁ : α, ∑ a₂ : α, ∑ b₂ : β,
        f a₁ b₁ * star (f a₂ b₁) * (f a₂ b₂ * star (f a₁ b₂)) := Finset.sum_comm
    _ = ∑ b₁ : β, ∑ a₁ : α, ∑ b₂ : β, ∑ a₂ : α,
        f a₁ b₁ * star (f a₂ b₁) * (f a₂ b₂ * star (f a₁ b₂)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b₁ : β, ∑ b₂ : β, ∑ a₁ : α, ∑ a₂ : α,
        f a₁ b₁ * star (f a₂ b₁) * (f a₂ b₂ * star (f a₁ b₂)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b₁ : β, ∑ b₂ : β, ∑ a₁ : α, ∑ a₂ : α,
        f a₁ b₁ * star (f a₁ b₂) * (f a₂ b₂ * star (f a₂ b₁)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma c20_trace_sq_pair12_eq_pair03 (T : Tensor 4 (fun _ => 2)) :
    (Matrix.trace (c14_unnormRDM T ({1, 2} : Finset (Fin 4)) *
      c14_unnormRDM T ({1, 2} : Finset (Fin 4)))).re =
    (Matrix.trace (c14_unnormRDM T ({0, 3} : Finset (Fin 4)) *
      c14_unnormRDM T ({0, 3} : Finset (Fin 4)))).re := by
  let f : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ := fun p r => T (c20_mk4 r.1 p.1 p.2 r.2)
  have h12 : (c14_unnormRDM T ({1, 2} : Finset (Fin 4))).submatrix
      (c19_prod_equiv_pair 1 2 (by decide)) (c19_prod_equiv_pair 1 2 (by decide)) =
      Matrix.of fun p₁ p₂ => ∑ r : Fin 2 × Fin 2, f p₁ r * star (f p₂ r) := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [Matrix.submatrix_apply, Matrix.of_apply, c14_unnormRDM]
    rw [← Equiv.sum_comp c20_compl12]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases r with ⟨a, d⟩
    rw [c20_combine_12, c20_combine_12]
  have h03 : (c14_unnormRDM T ({0, 3} : Finset (Fin 4))).submatrix
      (c19_prod_equiv_pair 0 3 (by decide)) (c19_prod_equiv_pair 0 3 (by decide)) =
      Matrix.of fun r₁ r₂ => ∑ p : Fin 2 × Fin 2, f p r₁ * star (f p r₂) := by
    ext ⟨a₁, d₁⟩ ⟨a₂, d₂⟩
    simp only [Matrix.submatrix_apply, Matrix.of_apply, c14_unnormRDM]
    rw [← Equiv.sum_comp c20_compl03]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨b, c⟩
    rw [c20_combine_03, c20_combine_03]
  rw [c19_trace_sq_eq_of_submatrix (c19_prod_equiv_pair 1 2 (by decide)) _ _ h12,
    c19_trace_sq_eq_of_submatrix (c19_prod_equiv_pair 0 3 (by decide)) _ _ h03,
    c20_trace_sq_bipartite f]

lemma c20_submatrix_pair01 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₂ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    (c14_unnormRDM (localFilterAct B Bmix) ({0, 1} : Finset (Fin 4))).submatrix
      (c19_prod_equiv_pair 0 1 (by decide)) (c19_prod_equiv_pair 0 1 (by decide)) =
    c15_kron (1 : Matrix (Fin 2) (Fin 2) ℂ) (B 1) *
      c15_ZMat ((2 * (1 + c13_dot3 u₂ u₃) : ℝ) : ℂ)
        (c13_blochMat u₃) (c13_blochMat u₂).transpose
        ((c13_blochMat u₃).transpose * (c13_blochMat u₂).transpose)
        (c13_blochMat u₃ * c13_blochMat u₂) *
      (c15_kron (1 : Matrix (Fin 2) (Fin 2) ℂ) (B 1)).conjTranspose := by
  ext ⟨i₀, i₁⟩ ⟨j₀, j₁⟩
  rw [c18_kron_one_ZMat_conj]
  simp only [Matrix.submatrix_apply, c14_unnormRDM]
  rw [← Equiv.sum_comp c20_compl01]
  simp only [Fintype.sum_prod_type, c20_combine_01, c20_bmix_filter_mk4 B hB0,
    c20_bmixT_mul_star, Finset.sum_add_distrib, c20_sum2_kl_left,
    c20_hB2_sum hB2, c20_hB3_sum hB3]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    ← c20_sum_blochMat_mul, Fin.sum_univ_two]
  ring

lemma c20_trace_sq_pair01 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) ({0, 1} : Finset (Fin 4)) *
      c14_unnormRDM (localFilterAct B Bmix) ({0, 1} : Finset (Fin 4)))).re =
    c15_N01 u₁ u₂ u₃ := by
  rw [c19_trace_sq_eq_of_submatrix (c19_prod_equiv_pair 0 1 (by decide)) _ _
    (c20_submatrix_pair01 B u₂ u₃ hB0 hB2 hB3),
    c18_trace_sq_conj, c18_kron_conjTranspose, c18_kron_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, hB1]
  exact c15_trace_sq_Z01 u₁ u₂ u₃

lemma c20_submatrix_pair03 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂) :
    (c14_unnormRDM (localFilterAct B Bmix) ({0, 3} : Finset (Fin 4))).submatrix
      (c19_prod_equiv_pair 0 3 (by decide)) (c19_prod_equiv_pair 0 3 (by decide)) =
    c15_kron (1 : Matrix (Fin 2) (Fin 2) ℂ) (B 3) *
      c15_ZMat ((2 * (1 + c13_dot3 u₁ u₂) : ℝ) : ℂ)
        (c13_blochMat u₁) (c13_blochMat u₂).transpose
        ((c13_blochMat u₁).transpose * (c13_blochMat u₂).transpose)
        (c13_blochMat u₁ * c13_blochMat u₂) *
      (c15_kron (1 : Matrix (Fin 2) (Fin 2) ℂ) (B 3)).conjTranspose := by
  ext ⟨i₀, i₃⟩ ⟨j₀, j₃⟩
  rw [c18_kron_one_ZMat_conj]
  simp only [Matrix.submatrix_apply, c14_unnormRDM]
  rw [← Equiv.sum_comp c20_compl03]
  simp only [Fintype.sum_prod_type, c20_combine_03, c20_bmix_filter_mk4 B hB0,
    c20_bmixT_mul_star, Finset.sum_add_distrib, c20_sum2_kl_right,
    c20_hB1_sum hB1, c20_hB2_sum hB2]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    ← c20_sum_blochMat_mul, Fin.sum_univ_two]
  ring

lemma c20_trace_sq_pair12 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) ({1, 2} : Finset (Fin 4)) *
      c14_unnormRDM (localFilterAct B Bmix) ({1, 2} : Finset (Fin 4)))).re =
    c15_N12 u₁ u₂ u₃ := by
  rw [c20_trace_sq_pair12_eq_pair03,
    c19_trace_sq_eq_of_submatrix (c19_prod_equiv_pair 0 3 (by decide)) _ _
      (c20_submatrix_pair03 B u₁ u₂ hB0 hB1 hB2),
    c18_trace_sq_conj, c18_kron_conjTranspose, c18_kron_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, hB3]
  exact c15_trace_sq_Z12 u₁ u₂ u₃

lemma c20_bmix_unnormRDM_N2 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) ({0, 1} : Finset (Fin 4)) *
      c14_unnormRDM (localFilterAct B Bmix) ({0, 1} : Finset (Fin 4)))).re +
    (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) ({1, 2} : Finset (Fin 4)) *
      c14_unnormRDM (localFilterAct B Bmix) ({1, 2} : Finset (Fin 4)))).re =
    c15_N2 u₁ u₂ u₃ := by
  rw [c20_trace_sq_pair01 B u₁ u₂ u₃ hB0 hB1 hB2 hB3,
    c20_trace_sq_pair12 B u₁ u₂ u₃ hB0 hB1 hB2 hB3]
  rfl

lemma c20_bmix_single_copy_upper_of_num
    (hnum : ∀ (u₁ u₂ u₃ : Fin 3 → ℝ),
      c13_normSq3 u₁ < 1 → c13_normSq3 u₂ < 1 → c13_normSq3 u₃ < 1 →
      0 ≤ 4225 * c15_N1 u₁ u₂ u₃ + 9940 * c15_N2 u₁ u₂ u₃ -
        19950 * (c15_D_poly u₁ u₂ u₃) ^ 2) :
    squareCroftonSup Bmix ≤ (221 : ℝ) / 100 :=
  c19_bmix_single_copy_upper_of_num_and_traces hnum
    c20_bmix_unnormRDM_N1 c20_bmix_unnormRDM_N2

theorem c20_bmix_refutes_target_3_of_num
    (hnum : ∀ (u₁ u₂ u₃ : Fin 3 → ℝ),
      c13_normSq3 u₁ < 1 → c13_normSq3 u₂ < 1 → c13_normSq3 u₃ < 1 →
      0 ≤ 4225 * c15_N1 u₁ u₂ u₃ + 9940 * c15_N2 u₁ u₂ u₃ -
        19950 * (c15_D_poly u₁ u₂ u₃) ^ 2) :
    ¬ (∀ (d₁ d₂ : Fin 4 → ℕ) (T : Tensor 4 d₁) (U : Tensor 4 d₂),
        T ≠ 0 → U ≠ 0 →
        squareCroftonSup (tensorProd T U) =
          squareCroftonSup T + squareCroftonSup U) :=
  c13_bmix_refutes_target_3_of_222 (by linarith [c20_bmix_single_copy_upper_of_num hnum])

lemma c21_Q2_pos (P Q Z : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 < 1 - P - Q) (hZ : 0 ≤ Z) (hPQ : Z ≤ P * Q) :
    0 < -26872775*P ^ 4 - 9331572*P ^ 3*Q - 192602572*P ^ 3 + 163496630*P ^ 2*Q ^ 2 - 192003420*P ^ 2*Q + 116822672*P ^ 2*Z - 168375378*P ^ 2 - 9331572*P*Q ^ 3 + 394838012*P*Q ^ 2 - 415821216*P*Q*Z - 428475180*P*Q + 617979680*P*Z + 229720100*P - 26872775*Q ^ 4 + 40771116*Q ^ 3 + 116822672*Q ^ 2*Z + 118904558*Q ^ 2 - 668982816*Q*Z - 162519300*Q + 91087936*Z ^ 2 + 335854928*Z + 158130625 := by
  set A := 1 - P - Q
  set W := P * Q - Z
  have hW : 0 ≤ W := by simp only [W]; linarith
  have h_id : -26872775*P ^ 4 - 9331572*P ^ 3*Q - 192602572*P ^ 3 + 163496630*P ^ 2*Q ^ 2 - 192003420*P ^ 2*Q + 116822672*P ^ 2*Z - 168375378*P ^ 2 - 9331572*P*Q ^ 3 + 394838012*P*Q ^ 2 - 415821216*P*Q*Z - 428475180*P*Q + 617979680*P*Z + 229720100*P - 26872775*Q ^ 4 + 40771116*Q ^ 3 + 116822672*Q ^ 2*Z + 118904558*Q ^ 2 - 668982816*Q*Z - 162519300*Q + 91087936*Z ^ 2 + 335854928*Z + 158130625 =
      (158130625 * A ^ 4 + 862242600 * A ^ 3 * P + 470003200 * A ^ 3 * Q +
        1469568672 * A ^ 2 * P ^ 2 + 1670694720 * A ^ 2 * P * Q + 580130408 * A ^ 2 * Q ^ 2 +
        792329472 * A * P ^ 3 + 1402625664 * A * P ^ 2 * Q + 1387308768 * A * P * Q ^ 2 +
        423544832 * A * Q ^ 3 + 610296192 * P ^ 2 * Q ^ 2 + 393990976 * P * Q ^ 3 +
        128414224 * Q ^ 4) +
      Z * (335854928 * A ^ 2 + 1289689536 * A * P + 2727040 * A * Q +
        1070657280 * P ^ 2 + 204885504 * P * Q) +
      216305216 * Q ^ 2 * W + 91087936 * Z ^ 2 := by
    simp only [A, W]; ring
  rw [h_id]
  positivity

lemma c21_Q3_0_nonneg (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 ≤ 1 - P - Q) :
    0 ≤ -71750309250*P ^ 6 - 111123159440*P ^ 5*Q - 188546397828*P ^ 5 + 334850009874*P ^ 4*Q ^ 2 - 727382529344*P ^ 4*Q + 1099805802834*P ^ 4 + 474666594560*P ^ 3*Q ^ 3 - 1645971912264*P ^ 3*Q ^ 2 + 1791561078688*P ^ 3*Q - 1478150657784*P ^ 3 + 334850009874*P ^ 2*Q ^ 4 - 612554999232*P ^ 2*Q ^ 3 + 1647812869164*P ^ 2*Q ^ 2 - 1097349294784*P ^ 2*Q + 797335773378*P ^ 2 - 111123159440*P*Q ^ 5 - 198764299668*P*Q ^ 4 + 249983197056*P*Q ^ 3 - 895302870216*P*Q ^ 2 + 285161268080*P*Q - 186208940100*P - 71750309250*Q ^ 6 + 127992295520*Q ^ 5 + 283770272418*Q ^ 4 - 511492402112*Q ^ 3 + 558611903442*Q ^ 2 - 140867363200*Q + 27514728750 := by
  set A := 1 - P - Q
  have hq : 0 ≤ 6497 * A ^ 2 - 23660 * A * Q + 57460 * Q ^ 2 := by
    have h1 : 6497 * (6497 * A ^ 2 - 23660 * A * Q + 57460 * Q ^ 2) =
        (6497 * A - 11830 * Q) ^ 2 + 233368720 * Q ^ 2 := by ring
    nlinarith [sq_nonneg (6497 * A - 11830 * Q), sq_nonneg Q]
  have h_id : 43506 * (-71750309250*P ^ 6 - 111123159440*P ^ 5*Q - 188546397828*P ^ 5 + 334850009874*P ^ 4*Q ^ 2 - 727382529344*P ^ 4*Q + 1099805802834*P ^ 4 + 474666594560*P ^ 3*Q ^ 3 - 1645971912264*P ^ 3*Q ^ 2 + 1791561078688*P ^ 3*Q - 1478150657784*P ^ 3 + 334850009874*P ^ 2*Q ^ 4 - 612554999232*P ^ 2*Q ^ 3 + 1647812869164*P ^ 2*Q ^ 2 - 1097349294784*P ^ 2*Q + 797335773378*P ^ 2 - 111123159440*P*Q ^ 5 - 198764299668*P*Q ^ 4 + 249983197056*P*Q ^ 3 - 895302870216*P*Q ^ 2 + 285161268080*P*Q - 186208940100*P - 71750309250*Q ^ 6 + 127992295520*Q ^ 5 + 283770272418*Q ^ 4 - 511492402112*Q ^ 3 + 558611903442*Q ^ 2 - 140867363200*Q + 27514728750) =
      (12575 * A ^ 2 + 14712 * A * P + 11332 * A * Q + 11332 * Q ^ 2) *
      (624 * (-3397 * A ^ 2 + 43506 * A * P - 30335 * A * Q - 22664 * Q ^ 2) ^ 2 +
       12 * (6497 * A ^ 2 - 23660 * A * Q + 57460 * Q ^ 2) *
         (1128631 * A ^ 2 + 2435114 * A * Q + 1059542 * Q ^ 2)) := by
    simp only [A]; ring
  have h_rhs : 0 ≤ 43506 * (-71750309250*P ^ 6 - 111123159440*P ^ 5*Q - 188546397828*P ^ 5 + 334850009874*P ^ 4*Q ^ 2 - 727382529344*P ^ 4*Q + 1099805802834*P ^ 4 + 474666594560*P ^ 3*Q ^ 3 - 1645971912264*P ^ 3*Q ^ 2 + 1791561078688*P ^ 3*Q - 1478150657784*P ^ 3 + 334850009874*P ^ 2*Q ^ 4 - 612554999232*P ^ 2*Q ^ 3 + 1647812869164*P ^ 2*Q ^ 2 - 1097349294784*P ^ 2*Q + 797335773378*P ^ 2 - 111123159440*P*Q ^ 5 - 198764299668*P*Q ^ 4 + 249983197056*P*Q ^ 3 - 895302870216*P*Q ^ 2 + 285161268080*P*Q - 186208940100*P - 71750309250*Q ^ 6 + 127992295520*Q ^ 5 + 283770272418*Q ^ 4 - 511492402112*Q ^ 3 + 558611903442*Q ^ 2 - 140867363200*Q + 27514728750) := by
    rw [h_id]
    positivity
  linarith

lemma c21_Q3_nonneg (P Q Z : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 ≤ 1 - P - Q) (hZ : 0 ≤ Z) (hPQ : Z ≤ P * Q) :
    0 ≤ -71750309250*P ^ 6 - 111123159440*P ^ 5*Q - 188546397828*P ^ 5 + 334850009874*P ^ 4*Q ^ 2 - 727382529344*P ^ 4*Q + 541625014940*P ^ 4*Z + 1099805802834*P ^ 4 + 474666594560*P ^ 3*Q ^ 3 - 1645971912264*P ^ 3*Q ^ 2 - 655709237488*P ^ 3*Q*Z + 1791561078688*P ^ 3*Q + 1609560416176*P ^ 3*Z - 1478150657784*P ^ 3 + 334850009874*P ^ 2*Q ^ 4 - 612554999232*P ^ 2*Q ^ 3 - 2107690585688*P ^ 2*Q ^ 2*Z + 1647812869164*P ^ 2*Q ^ 2 + 3726320799024*P ^ 2*Q*Z - 1097349294784*P ^ 2*Q - 755395411136*P ^ 2*Z ^ 2 - 5814396859704*P ^ 2*Z + 797335773378*P ^ 2 - 111123159440*P*Q ^ 5 - 198764299668*P*Q ^ 4 - 655709237488*P*Q ^ 3*Z + 249983197056*P*Q ^ 3 + 1656325750672*P*Q ^ 2*Z - 895302870216*P*Q ^ 2 + 3846649853056*P*Q*Z ^ 2 - 13229468607120*P*Q*Z + 285161268080*P*Q - 3723596455808*P*Z ^ 2 - 4345065165584*P*Z - 186208940100*P - 71750309250*Q ^ 6 + 127992295520*Q ^ 5 + 541625014940*Q ^ 4*Z + 283770272418*Q ^ 4 - 501751280240*Q ^ 3*Z - 511492402112*Q ^ 3 - 755395411136*Q ^ 2*Z ^ 2 - 2640747917240*Q ^ 2*Z + 558611903442*Q ^ 2 + 478368612992*Q*Z ^ 2 + 1180179468880*Q*Z - 140867363200*Q - 778619676928*Z ^ 3 + 16611680163904*Z ^ 2 + 8008276594172*Z + 27514728750 := by
  set A := 1 - P - Q
  set W := P * Q - Z
  have hW : 0 ≤ W := by simp only [W]; linarith
  have h0 : 0 ≤ -71750309250*P ^ 6 - 111123159440*P ^ 5*Q - 188546397828*P ^ 5 + 334850009874*P ^ 4*Q ^ 2 - 727382529344*P ^ 4*Q + 1099805802834*P ^ 4 + 474666594560*P ^ 3*Q ^ 3 - 1645971912264*P ^ 3*Q ^ 2 + 1791561078688*P ^ 3*Q - 1478150657784*P ^ 3 + 334850009874*P ^ 2*Q ^ 4 - 612554999232*P ^ 2*Q ^ 3 + 1647812869164*P ^ 2*Q ^ 2 - 1097349294784*P ^ 2*Q + 797335773378*P ^ 2 - 111123159440*P*Q ^ 5 - 198764299668*P*Q ^ 4 + 249983197056*P*Q ^ 3 - 895302870216*P*Q ^ 2 + 285161268080*P*Q - 186208940100*P - 71750309250*Q ^ 6 + 127992295520*Q ^ 5 + 283770272418*Q ^ 4 - 511492402112*Q ^ 3 + 558611903442*Q ^ 2 - 140867363200*Q + 27514728750 := c21_Q3_0_nonneg P Q hP hQ hA
  have h_id : -71750309250*P ^ 6 - 111123159440*P ^ 5*Q - 188546397828*P ^ 5 + 334850009874*P ^ 4*Q ^ 2 - 727382529344*P ^ 4*Q + 541625014940*P ^ 4*Z + 1099805802834*P ^ 4 + 474666594560*P ^ 3*Q ^ 3 - 1645971912264*P ^ 3*Q ^ 2 - 655709237488*P ^ 3*Q*Z + 1791561078688*P ^ 3*Q + 1609560416176*P ^ 3*Z - 1478150657784*P ^ 3 + 334850009874*P ^ 2*Q ^ 4 - 612554999232*P ^ 2*Q ^ 3 - 2107690585688*P ^ 2*Q ^ 2*Z + 1647812869164*P ^ 2*Q ^ 2 + 3726320799024*P ^ 2*Q*Z - 1097349294784*P ^ 2*Q - 755395411136*P ^ 2*Z ^ 2 - 5814396859704*P ^ 2*Z + 797335773378*P ^ 2 - 111123159440*P*Q ^ 5 - 198764299668*P*Q ^ 4 - 655709237488*P*Q ^ 3*Z + 249983197056*P*Q ^ 3 + 1656325750672*P*Q ^ 2*Z - 895302870216*P*Q ^ 2 + 3846649853056*P*Q*Z ^ 2 - 13229468607120*P*Q*Z + 285161268080*P*Q - 3723596455808*P*Z ^ 2 - 4345065165584*P*Z - 186208940100*P - 71750309250*Q ^ 6 + 127992295520*Q ^ 5 + 541625014940*Q ^ 4*Z + 283770272418*Q ^ 4 - 501751280240*Q ^ 3*Z - 511492402112*Q ^ 3 - 755395411136*Q ^ 2*Z ^ 2 - 2640747917240*Q ^ 2*Z + 558611903442*Q ^ 2 + 478368612992*Q*Z ^ 2 + 1180179468880*Q*Z - 140867363200*Q - 778619676928*Z ^ 3 + 16611680163904*Z ^ 2 + 8008276594172*Z + 27514728750 = (-71750309250*P ^ 6 - 111123159440*P ^ 5*Q - 188546397828*P ^ 5 + 334850009874*P ^ 4*Q ^ 2 - 727382529344*P ^ 4*Q + 1099805802834*P ^ 4 + 474666594560*P ^ 3*Q ^ 3 - 1645971912264*P ^ 3*Q ^ 2 + 1791561078688*P ^ 3*Q - 1478150657784*P ^ 3 + 334850009874*P ^ 2*Q ^ 4 - 612554999232*P ^ 2*Q ^ 3 + 1647812869164*P ^ 2*Q ^ 2 - 1097349294784*P ^ 2*Q + 797335773378*P ^ 2 - 111123159440*P*Q ^ 5 - 198764299668*P*Q ^ 4 + 249983197056*P*Q ^ 3 - 895302870216*P*Q ^ 2 + 285161268080*P*Q - 186208940100*P - 71750309250*Q ^ 6 + 127992295520*Q ^ 5 + 283770272418*Q ^ 4 - 511492402112*Q ^ 3 + 558611903442*Q ^ 2 - 140867363200*Q + 27514728750) +
      Z * ((8008276594172*A ^ 4 + 27688041211104*A ^ 3*P + 33213285845568*A ^ 3*Q + 29200067208576*A ^ 2*P ^ 2 + 73375193432832*A ^ 2*P*Q + 48949450054432*A ^ 2*Q ^ 2 + 8978677576704*A*P ^ 3 + 39208056408576*A*P ^ 2*Q + 60061093148544*A*P*Q ^ 2 + 29790397668608*A*Q ^ 3 + 6915876447744*P ^ 2*Q ^ 2 + 13216480409088*P*Q ^ 3 + 6587581880512*Q ^ 4) + Z * (16611680163904*A ^ 2 + 29499763872000*A*P + 33701728940800*A*Q + 12132688296960*P ^ 2 + 33046162661120*P*Q + 16334653365760*Q ^ 2) + 778619676928 * Z * W) := by
    simp only [A, W]; ring
  rw [h_id]
  positivity

lemma c21_G1_nonneg (P Q z : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 ≤ 1 - P - Q) :
    0 ≤ 14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
      2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * z ^ 2 := by
  have hA1 : 1 - P - Q ≤ 1 := by linarith
  have h1 : 0 ≤ (1 - P - Q) * (14712 - 4970 * (1 - P - Q)) := by nlinarith
  have h2 : 0 ≤ 2833 * (1 - P - Q + 2 * Q) ^ 2 := by positivity
  have h3 : 0 ≤ 19880 * z ^ 2 := by positivity
  linarith

lemma c21_G_linear_in_R (P Q R x y z : ℝ) :
    let A := 1 - P - Q
    let B := 1 - R
    let S := A + 2 * Q
    let t := 1 + x
    3366 * (4 * t - S) ^ 2 - 14712 * A * t ^ 2 - 14712 * A * B -
      2833 * B * S ^ 2 - 2833 * A ^ 2 + 4970 * A ^ 2 * B -
      14712 * A * y ^ 2 - 58848 * z * y * t + (11332 - 19880 * B) * z ^ 2 =
    (3366 * (4 * t - S) ^ 2 - 14712 * A * t ^ 2 - 14712 * A -
      2833 * S ^ 2 - 2833 * A ^ 2 + 4970 * A ^ 2 -
      14712 * A * y ^ 2 - 58848 * z * y * t - 8548 * z ^ 2) +
    R * (14712 * A - 4970 * A ^ 2 + 2833 * S ^ 2 + 19880 * z ^ 2) := by
  dsimp only
  ring

lemma c21_cholesky_3x3 (a b c d e f x y : ℝ) :
    f * (d * f - e ^ 2) * (a + 2 * b * x + 2 * c * y + d * x ^ 2 + 2 * e * x * y + f * y ^ 2) =
    (d * f - e ^ 2) * (f * y + e * x + c) ^ 2 +
    ((d * f - e ^ 2) * x + (f * b - e * c)) ^ 2 +
    f * (a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2) := by
  ring

lemma c21_D1_pos (P Q Z : ℝ) (hP : 0 < P) (hQ : 0 ≤ Q) (hA : 0 < 1 - P - Q) (hZ : 0 ≤ Z) :
    0 < -2137 * P ^ 3 - 894 * P ^ 2 * Q - 10438 * P ^ 2 + 12575 * P * Q ^ 2 -
      13818 * P * Q + 5168 * P * Z + 12575 * P - 14712 * Q * Z + 14712 * Z := by
  set A := 1 - P - Q
  have h_id : -2137 * P ^ 3 - 894 * P ^ 2 * Q - 10438 * P ^ 2 + 12575 * P * Q ^ 2 -
      13818 * P * Q + 5168 * P * Z + 12575 * P - 14712 * Q * Z + 14712 * Z =
      P * (12575 * A ^ 2 + 14712 * A * P + 11332 * A * Q + 11332 * Q ^ 2) +
      Z * (14712 * A + 19880 * P) := by
    simp only [A]; ring
  rw [h_id]
  positivity

lemma c21_normSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ c13_normSq3 u := by
  simp only [c13_normSq3, c13_dot3]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

lemma c21_weighted_purity_num_eq_sym_poly (u₁ u₂ u₃ : Fin 3 → ℝ) :
    let p : Fin 3 → ℝ := fun i => (u₁ i + u₃ i) / 2
    let q : Fin 3 → ℝ := fun i => (u₁ i - u₃ i) / 2
    let P := c13_normSq3 p
    let Q := c13_normSq3 q
    let R := c13_normSq3 u₂
    let x := c13_dot3 p u₂
    let y := c13_dot3 q u₂
    let z := c13_dot3 p q
    let A := 1 - P - Q
    let B := 1 - R
    let S := A + 2 * Q
    let t := 1 + x
    4225 * c15_N1 u₁ u₂ u₃ + 9940 * c15_N2 u₁ u₂ u₃ -
      19950 * (c15_D_poly u₁ u₂ u₃) ^ 2 =
    80 * (3366 * (4 * t - S) ^ 2 - 14712 * A * t ^ 2 - 14712 * A * B -
      2833 * B * S ^ 2 - 2833 * A ^ 2 + 4970 * A ^ 2 * B -
      14712 * A * y ^ 2 - 58848 * z * y * t + (11332 - 19880 * B) * z ^ 2) := by
  dsimp only
  rw [c15_weighted_purity_num_factored, c15_D_poly_eq_normSq]
  set p : Fin 3 → ℝ := fun i => (u₁ i + u₃ i) / 2
  set q : Fin 3 → ℝ := fun i => (u₁ i - u₃ i) / 2
  have hu1 : c13_normSq3 u₁ = c13_normSq3 p + 2 * c13_dot3 p q + c13_normSq3 q := by
    simp only [p, q, c13_normSq3, c13_dot3]; ring
  have hu3 : c13_normSq3 u₃ = c13_normSq3 p - 2 * c13_dot3 p q + c13_normSq3 q := by
    simp only [p, q, c13_normSq3, c13_dot3]; ring
  have hd12 : c13_dot3 u₁ u₂ = c13_dot3 p u₂ + c13_dot3 q u₂ := by
    simp only [p, q, c13_dot3]; ring
  have hd23 : c13_dot3 u₂ u₃ = c13_dot3 p u₂ - c13_dot3 q u₂ := by
    simp only [p, q, c13_dot3]; ring
  have hd13 : c13_dot3 u₁ u₃ = c13_normSq3 p - c13_normSq3 q := by
    simp only [p, q, c13_normSq3, c13_dot3]; ring
  have hsum : c13_normSq3 (fun i => u₁ i + 2 * u₂ i + u₃ i) =
      4 * (c13_normSq3 p + 2 * c13_dot3 p u₂ + c13_normSq3 u₂) := by
    simp only [p, c13_normSq3, c13_dot3]; ring
  rw [hu1, hu3, hd12, hd23, hd13, hsum]
  ring

lemma c21_weighted_purity_num_of_sym_poly
    (hsym : ∀ (P Q R x y z : ℝ),
      0 ≤ P → 0 ≤ Q → 0 ≤ R → 0 < 1 - P - Q → 0 < 1 - R →
      0 < (1 - P - Q) ^ 2 - 4 * z ^ 2 →
      x ^ 2 ≤ P * R → z ^ 2 ≤ P * Q → y ^ 2 ≤ Q * R →
      0 ≤ P * Q * R + 2 * x * y * z - P * y ^ 2 - Q * x ^ 2 - R * z ^ 2 →
      let A := 1 - P - Q; let B := 1 - R; let S := A + 2 * Q; let t := 1 + x
      0 ≤ 3366 * (4 * t - S) ^ 2 - 14712 * A * t ^ 2 - 14712 * A * B -
        2833 * B * S ^ 2 - 2833 * A ^ 2 + 4970 * A ^ 2 * B -
        14712 * A * y ^ 2 - 58848 * z * y * t + (11332 - 19880 * B) * z ^ 2)
    (u₁ u₂ u₃ : Fin 3 → ℝ)
    (h1 : c13_normSq3 u₁ < 1) (h2 : c13_normSq3 u₂ < 1) (h3 : c13_normSq3 u₃ < 1) :
    0 ≤ 4225 * c15_N1 u₁ u₂ u₃ + 9940 * c15_N2 u₁ u₂ u₃ -
      19950 * (c15_D_poly u₁ u₂ u₃) ^ 2 := by
  rw [c21_weighted_purity_num_eq_sym_poly]
  set p : Fin 3 → ℝ := fun i => (u₁ i + u₃ i) / 2
  set q : Fin 3 → ℝ := fun i => (u₁ i - u₃ i) / 2
  set P := c13_normSq3 p
  set Q := c13_normSq3 q
  set R := c13_normSq3 u₂
  set x := c13_dot3 p u₂
  set y := c13_dot3 q u₂
  set z := c13_dot3 p q
  have hu1 : c13_normSq3 u₁ = P + 2 * z + Q := by
    simp only [P, Q, z, p, q, c13_normSq3, c13_dot3]; ring
  have hu3 : c13_normSq3 u₃ = P - 2 * z + Q := by
    simp only [P, Q, z, p, q, c13_normSq3, c13_dot3]; ring
  have hA : 0 < 1 - P - Q := by linarith
  have hB : 0 < 1 - R := by linarith
  have hAz : 0 < (1 - P - Q) ^ 2 - 4 * z ^ 2 := by
    have hprod : 0 < (1 - c13_normSq3 u₁) * (1 - c13_normSq3 u₃) :=
      mul_pos (by linarith) (by linarith)
    have heq : (1 - P - Q) ^ 2 - 4 * z ^ 2 = (1 - c13_normSq3 u₁) * (1 - c13_normSq3 u₃) := by
      rw [hu1, hu3]; ring
    linarith
  have hGram : 0 ≤ P * Q * R + 2 * x * y * z - P * y ^ 2 - Q * x ^ 2 - R * z ^ 2 := by
    have hg := c15_gram_det_nonneg p q u₂
    have heq : P * Q * R + 2 * x * y * z - P * y ^ 2 - Q * x ^ 2 - R * z ^ 2 =
        c13_normSq3 p * c13_normSq3 q * c13_normSq3 u₂ +
        2 * c13_dot3 p q * c13_dot3 p u₂ * c13_dot3 q u₂ -
        c13_normSq3 p * (c13_dot3 q u₂) ^ 2 -
        c13_normSq3 q * (c13_dot3 p u₂) ^ 2 -
        c13_normSq3 u₂ * (c13_dot3 p q) ^ 2 := by
      simp only [P, Q, R, x, y, z]; ring
    linarith
  have hG := hsym P Q R x y z (c21_normSq3_nonneg p) (c21_normSq3_nonneg q)
    (c21_normSq3_nonneg u₂) hA hB hAz (c15_cauchy_schwarz_dot3 p u₂)
    (c15_cauchy_schwarz_dot3 p q) (c15_cauchy_schwarz_dot3 q u₂) hGram
  dsimp only at hG ⊢
  linarith

lemma c21_D_mul_G_ge_H (P Q R x y z : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 ≤ 1 - P - Q)
    (hGram : 0 ≤ P * Q * R + 2 * x * y * z - P * y ^ 2 - Q * x ^ 2 - R * z ^ 2) :
    let A := 1 - P - Q
    let B := 1 - R
    let S := A + 2 * Q
    let t := 1 + x
    let D := P * Q - z ^ 2
    let G0 := 3366 * (4 * t - S) ^ 2 - 14712 * A * t ^ 2 - 14712 * A -
      2833 * S ^ 2 - 2833 * A ^ 2 + 4970 * A ^ 2 -
      14712 * A * y ^ 2 - 58848 * z * y * t - 8548 * z ^ 2
    let G1 := 14712 * A - 4970 * A ^ 2 + 2833 * S ^ 2 + 19880 * z ^ 2
    D * G0 + (P * y ^ 2 + Q * x ^ 2 - 2 * x * y * z) * G1 ≤
      D * (3366 * (4 * t - S) ^ 2 - 14712 * A * t ^ 2 - 14712 * A * B -
        2833 * B * S ^ 2 - 2833 * A ^ 2 + 4970 * A ^ 2 * B -
        14712 * A * y ^ 2 - 58848 * z * y * t + (11332 - 19880 * B) * z ^ 2) := by
  dsimp only
  rw [c21_G_linear_in_R P Q R x y z]
  have hG1 : 0 ≤ 14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
      2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * z ^ 2 :=
    c21_G1_nonneg P Q z hP hQ hA
  have hDR : 0 ≤ (P * Q - z ^ 2) * R - (P * y ^ 2 + Q * x ^ 2 - 2 * x * y * z) := by linarith
  have hmul := mul_nonneg hDR hG1
  nlinarith

lemma c21_sym_poly_nonneg_of_strict
    (hstrict : ∀ (P Q R x y z : ℝ),
      0 < P → 0 ≤ Q → 0 ≤ R → 0 < 1 - P - Q → 0 < 1 - R →
      0 < (1 - P - Q) ^ 2 - 4 * z ^ 2 →
      x ^ 2 ≤ P * R → z ^ 2 < P * Q → y ^ 2 ≤ Q * R →
      0 ≤ P * Q * R + 2 * x * y * z - P * y ^ 2 - Q * x ^ 2 - R * z ^ 2 →
      let A := 1 - P - Q; let B := 1 - R; let S := A + 2 * Q; let t := 1 + x
      0 ≤ 3366 * (4 * t - S) ^ 2 - 14712 * A * t ^ 2 - 14712 * A * B -
        2833 * B * S ^ 2 - 2833 * A ^ 2 + 4970 * A ^ 2 * B -
        14712 * A * y ^ 2 - 58848 * z * y * t + (11332 - 19880 * B) * z ^ 2)
    (P Q R x y z : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hA : 0 < 1 - P - Q) (hB : 0 < 1 - R)
    (hAz : 0 < (1 - P - Q) ^ 2 - 4 * z ^ 2)
    (hPR : x ^ 2 ≤ P * R) (hPQ : z ^ 2 ≤ P * Q) (hQR : y ^ 2 ≤ Q * R)
    (hGram : 0 ≤ P * Q * R + 2 * x * y * z - P * y ^ 2 - Q * x ^ 2 - R * z ^ 2) :
    let A := 1 - P - Q; let B := 1 - R; let S := A + 2 * Q; let t := 1 + x
    0 ≤ 3366 * (4 * t - S) ^ 2 - 14712 * A * t ^ 2 - 14712 * A * B -
      2833 * B * S ^ 2 - 2833 * A ^ 2 + 4970 * A ^ 2 * B -
      14712 * A * y ^ 2 - 58848 * z * y * t + (11332 - 19880 * B) * z ^ 2 := by
  let g : ℝ → ℝ := fun ε =>
    let A := 1 - (P + ε) - (Q + ε)
    let B := 1 - R
    let S := A + 2 * (Q + ε)
    let t := 1 + x
    3366 * (4 * t - S) ^ 2 - 14712 * A * t ^ 2 - 14712 * A * B -
      2833 * B * S ^ 2 - 2833 * A ^ 2 + 4970 * A ^ 2 * B -
      14712 * A * y ^ 2 - 58848 * z * y * t + (11332 - 19880 * B) * z ^ 2
  have hg0 : g 0 =
      3366 * (4 * (1 + x) - (1 - P - Q + 2 * Q)) ^ 2 -
      14712 * (1 - P - Q) * (1 + x) ^ 2 - 14712 * (1 - P - Q) * (1 - R) -
      2833 * (1 - R) * (1 - P - Q + 2 * Q) ^ 2 - 2833 * (1 - P - Q) ^ 2 +
      4970 * (1 - P - Q) ^ 2 * (1 - R) - 14712 * (1 - P - Q) * y ^ 2 -
      58848 * z * y * (1 + x) + (11332 - 19880 * (1 - R)) * z ^ 2 := by
    dsimp only [g]; ring
  dsimp only
  rw [← hg0]
  have hcont : Continuous g := by
    dsimp only [g]
    fun_prop
  set δ := min ((1 - P - Q) / 4) (((1 - P - Q) ^ 2 - 4 * z ^ 2) / (4 * (1 - P - Q)))
  have hδ : 0 < δ := by positivity
  have h_pos : ∀ ε, 0 < ε → ε < δ → 0 ≤ g ε := by
    intro ε hε0 hεδ
    have hA' : 0 < 1 - (P + ε) - (Q + ε) := by
      have : ε < (1 - P - Q) / 4 := lt_of_lt_of_le hεδ (min_le_left _ _)
      linarith
    have hAz' : 0 < (1 - (P + ε) - (Q + ε)) ^ 2 - 4 * z ^ 2 := by
      have h1 : ε < ((1 - P - Q) ^ 2 - 4 * z ^ 2) / (4 * (1 - P - Q)) :=
        lt_of_lt_of_le hεδ (min_le_right _ _)
      have h3 : ε * (4 * (1 - P - Q)) < (1 - P - Q) ^ 2 - 4 * z ^ 2 :=
        (lt_div_iff₀ (by linarith)).mp h1
      nlinarith [sq_nonneg ε]
    have hGram' : 0 ≤ (P + ε) * (Q + ε) * R + 2 * x * y * z -
        (P + ε) * y ^ 2 - (Q + ε) * x ^ 2 - R * z ^ 2 := by
      have h_id : (P + ε) * (Q + ε) * R + 2 * x * y * z -
          (P + ε) * y ^ 2 - (Q + ε) * x ^ 2 - R * z ^ 2 =
          (P * Q * R + 2 * x * y * z - P * y ^ 2 - Q * x ^ 2 - R * z ^ 2) +
          ε * (Q * R - y ^ 2) + ε * (P * R - x ^ 2) + ε ^ 2 * R := by ring
      rw [h_id]
      have h_t1 : 0 ≤ ε * (Q * R - y ^ 2) := mul_nonneg hε0.le (by linarith)
      have h_t2 : 0 ≤ ε * (P * R - x ^ 2) := mul_nonneg hε0.le (by linarith)
      have h_t3 : 0 ≤ ε ^ 2 * R := by positivity
      linarith
    exact hstrict (P + ε) (Q + ε) R x y z (by linarith) (by linarith) hR hA' hB hAz'
      (by nlinarith) (by nlinarith) (by nlinarith) hGram'
  by_contra hlt
  have hlt : g 0 < 0 := lt_of_not_ge hlt
  obtain ⟨η, hη, hcont'⟩ := Metric.continuous_iff.mp hcont 0 (-g 0) (by linarith)
  set ε := min δ η / 2
  have hε0 : 0 < ε := by positivity
  have hεδ : ε < δ := by
    have h1 : min δ η ≤ δ := min_le_left δ η
    have h2 : ε = min δ η / 2 := rfl
    linarith
  have hεη : ε < η := by
    have h1 : min δ η ≤ η := min_le_right δ η
    have h2 : ε = min δ η / 2 := rfl
    linarith
  have hdist : dist ε 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact hεη
  have hge : 0 ≤ g ε := h_pos ε hε0 hεδ
  have hgd : dist (g ε) (g 0) < -g 0 := hcont' ε hdist
  rw [Real.dist_eq, abs_lt] at hgd
  linarith

lemma c22_cholesky_minors_factored
    (P Q z D G1 d0 f0 e0 g00 g01 : ℝ) (hD : D = P * Q - z ^ 2) :
    let d := D * d0 + Q * G1
    let f := D * f0 + P * G1
    let e := z * (D * e0 - G1)
    let a := D * g00
    let b := D * g01
    let c := D * e0 * z
    let Q2 := D * (d0 * f0 - z ^ 2 * e0 ^ 2) +
      G1 * (P * d0 + Q * f0 + 2 * z ^ 2 * e0) + G1 ^ 2
    let Q3 := g00 * Q2 + 2 * g01 * e0 * z ^ 2 * (D * e0 - G1) -
      d * z ^ 2 * e0 ^ 2 - f * g01 ^ 2
    d * f - e ^ 2 = D * Q2 ∧
      a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2 = D ^ 2 * Q3 := by
  dsimp only
  subst hD
  constructor <;> ring

lemma c22_H_quad_form (P Q x y z A S D G1 : ℝ) :
    let t := 1 + x
    let G0 := 3366 * (4 * t - S) ^ 2 - 14712 * A * t ^ 2 - 14712 * A - 2833 * S ^ 2 -
      2833 * A ^ 2 + 4970 * A ^ 2 - 14712 * A * y ^ 2 - 58848 * z * y * t - 8548 * z ^ 2
    let d0 := 53856 - 14712 * A
    let f0 := -14712 * A
    let e0 := (-29424 : ℝ)
    let g00 := 2137 * A ^ 2 - 29424 * A + 533 * S ^ 2 - 26928 * S - 8548 * z ^ 2 + 53856
    let g01 := -14712 * A - 13464 * S + 53856
    let d := D * d0 + Q * G1
    let f := D * f0 + P * G1
    let e := z * (D * e0 - G1)
    let a := D * g00
    let b := D * g01
    let c := D * e0 * z
    D * G0 + (P * y ^ 2 + Q * x ^ 2 - 2 * x * y * z) * G1 =
      a + 2 * b * x + 2 * c * y + d * x ^ 2 + 2 * e * x * y + f * y ^ 2 := by
  dsimp only
  ring

lemma c22_f_pos_of_D1 (P Q Z : ℝ) (hP : 0 < P) (hQ : 0 ≤ Q) (hA : 0 < 1 - P - Q) (hZ : 0 ≤ Z) :
    0 < (P * Q - Z) * (-14712 * (1 - P - Q)) +
      P * (14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
        2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * Z) := by
  have h := c21_D1_pos P Q Z hP hQ hA hZ
  have heq :
      (P * Q - Z) * (-14712 * (1 - P - Q)) +
        P * (14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
          2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * Z) =
      -2137 * P ^ 3 - 894 * P ^ 2 * Q - 10438 * P ^ 2 + 12575 * P * Q ^ 2 -
        13818 * P * Q + 5168 * P * Z + 12575 * P - 14712 * Q * Z + 14712 * Z := by
    ring
  linarith

lemma c22_Q2_pos_bridge (P Q Z : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 < 1 - P - Q)
    (hZ : 0 ≤ Z) (hPQ : Z ≤ P * Q) :
    0 < (P * Q - Z) * ((53856 - 14712 * (1 - P - Q)) * (-14712 * (1 - P - Q)) -
        Z * (-29424 : ℝ) ^ 2) +
      (14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
        2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * Z) *
        (P * (53856 - 14712 * (1 - P - Q)) + Q * (-14712 * (1 - P - Q)) +
          2 * Z * (-29424)) +
      (14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
        2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * Z) ^ 2 := by
  have h := c21_Q2_pos P Q Z hP hQ hA hZ hPQ
  have heq :
      (P * Q - Z) * ((53856 - 14712 * (1 - P - Q)) * (-14712 * (1 - P - Q)) -
          Z * (-29424 : ℝ) ^ 2) +
        (14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
          2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * Z) *
          (P * (53856 - 14712 * (1 - P - Q)) + Q * (-14712 * (1 - P - Q)) +
            2 * Z * (-29424)) +
        (14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
          2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * Z) ^ 2 =
      -26872775*P ^ 4 - 9331572*P ^ 3*Q - 192602572*P ^ 3 + 163496630*P ^ 2*Q ^ 2 - 192003420*P ^ 2*Q + 116822672*P ^ 2*Z - 168375378*P ^ 2 - 9331572*P*Q ^ 3 + 394838012*P*Q ^ 2 - 415821216*P*Q*Z - 428475180*P*Q + 617979680*P*Z + 229720100*P - 26872775*Q ^ 4 + 40771116*Q ^ 3 + 116822672*Q ^ 2*Z + 118904558*Q ^ 2 - 668982816*Q*Z - 162519300*Q + 91087936*Z ^ 2 + 335854928*Z + 158130625 := by
    ring
  linarith

lemma c22_Q3_nonneg_bridge (P Q Z : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 ≤ 1 - P - Q)
    (hZ : 0 ≤ Z) (hPQ : Z ≤ P * Q) :
    let A := 1 - P - Q
    let S := A + 2 * Q
    let D := P * Q - Z
    let G1 := 14712 * A - 4970 * A ^ 2 + 2833 * S ^ 2 + 19880 * Z
    let d0 := 53856 - 14712 * A
    let f0 := -14712 * A
    let e0 := (-29424 : ℝ)
    let g00 := 2137 * A ^ 2 - 29424 * A + 533 * S ^ 2 - 26928 * S - 8548 * Z + 53856
    let g01 := -14712 * A - 13464 * S + 53856
    let d := D * d0 + Q * G1
    let f := D * f0 + P * G1
    let Q2 := D * (d0 * f0 - Z * e0 ^ 2) +
      G1 * (P * d0 + Q * f0 + 2 * Z * e0) + G1 ^ 2
    0 ≤ g00 * Q2 + 2 * g01 * e0 * Z * (D * e0 - G1) -
      d * Z * e0 ^ 2 - f * g01 ^ 2 := by
  dsimp only
  have h := c21_Q3_nonneg P Q Z hP hQ hA hZ hPQ
  have hQ2 :
      (P * Q - Z) * ((53856 - 14712 * (1 - P - Q)) * (-14712 * (1 - P - Q)) -
          Z * (-29424 : ℝ) ^ 2) +
        (14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
          2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * Z) *
          (P * (53856 - 14712 * (1 - P - Q)) + Q * (-14712 * (1 - P - Q)) +
            2 * Z * (-29424)) +
        (14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
          2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * Z) ^ 2 =
      -26872775*P ^ 4 - 9331572*P ^ 3*Q - 192602572*P ^ 3 + 163496630*P ^ 2*Q ^ 2 - 192003420*P ^ 2*Q + 116822672*P ^ 2*Z - 168375378*P ^ 2 - 9331572*P*Q ^ 3 + 394838012*P*Q ^ 2 - 415821216*P*Q*Z - 428475180*P*Q + 617979680*P*Z + 229720100*P - 26872775*Q ^ 4 + 40771116*Q ^ 3 + 116822672*Q ^ 2*Z + 118904558*Q ^ 2 - 668982816*Q*Z - 162519300*Q + 91087936*Z ^ 2 + 335854928*Z + 158130625 := by
    ring
  rw [hQ2]
  have heq :
      (2137 * (1 - P - Q) ^ 2 - 29424 * (1 - P - Q) + 533 * (1 - P - Q + 2 * Q) ^ 2 -
        26928 * (1 - P - Q + 2 * Q) - 8548 * Z + 53856) *
        (-26872775*P ^ 4 - 9331572*P ^ 3*Q - 192602572*P ^ 3 + 163496630*P ^ 2*Q ^ 2 - 192003420*P ^ 2*Q + 116822672*P ^ 2*Z - 168375378*P ^ 2 - 9331572*P*Q ^ 3 + 394838012*P*Q ^ 2 - 415821216*P*Q*Z - 428475180*P*Q + 617979680*P*Z + 229720100*P - 26872775*Q ^ 4 + 40771116*Q ^ 3 + 116822672*Q ^ 2*Z + 118904558*Q ^ 2 - 668982816*Q*Z - 162519300*Q + 91087936*Z ^ 2 + 335854928*Z + 158130625) +
      2 * (-14712 * (1 - P - Q) - 13464 * (1 - P - Q + 2 * Q) + 53856) * (-29424 : ℝ) * Z *
        ((P * Q - Z) * (-29424 : ℝ) -
          (14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
            2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * Z)) -
      ((P * Q - Z) * (53856 - 14712 * (1 - P - Q)) +
        Q * (14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
          2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * Z)) * Z * (-29424 : ℝ) ^ 2 -
      ((P * Q - Z) * (-14712 * (1 - P - Q)) +
        P * (14712 * (1 - P - Q) - 4970 * (1 - P - Q) ^ 2 +
          2833 * (1 - P - Q + 2 * Q) ^ 2 + 19880 * Z)) *
        (-14712 * (1 - P - Q) - 13464 * (1 - P - Q + 2 * Q) + 53856) ^ 2 =
      -71750309250*P ^ 6 - 111123159440*P ^ 5*Q - 188546397828*P ^ 5 + 334850009874*P ^ 4*Q ^ 2 - 727382529344*P ^ 4*Q + 541625014940*P ^ 4*Z + 1099805802834*P ^ 4 + 474666594560*P ^ 3*Q ^ 3 - 1645971912264*P ^ 3*Q ^ 2 - 655709237488*P ^ 3*Q*Z + 1791561078688*P ^ 3*Q + 1609560416176*P ^ 3*Z - 1478150657784*P ^ 3 + 334850009874*P ^ 2*Q ^ 4 - 612554999232*P ^ 2*Q ^ 3 - 2107690585688*P ^ 2*Q ^ 2*Z + 1647812869164*P ^ 2*Q ^ 2 + 3726320799024*P ^ 2*Q*Z - 1097349294784*P ^ 2*Q - 755395411136*P ^ 2*Z ^ 2 - 5814396859704*P ^ 2*Z + 797335773378*P ^ 2 - 111123159440*P*Q ^ 5 - 198764299668*P*Q ^ 4 - 655709237488*P*Q ^ 3*Z + 249983197056*P*Q ^ 3 + 1656325750672*P*Q ^ 2*Z - 895302870216*P*Q ^ 2 + 3846649853056*P*Q*Z ^ 2 - 13229468607120*P*Q*Z + 285161268080*P*Q - 3723596455808*P*Z ^ 2 - 4345065165584*P*Z - 186208940100*P - 71750309250*Q ^ 6 + 127992295520*Q ^ 5 + 541625014940*Q ^ 4*Z + 283770272418*Q ^ 4 - 501751280240*Q ^ 3*Z - 511492402112*Q ^ 3 - 755395411136*Q ^ 2*Z ^ 2 - 2640747917240*Q ^ 2*Z + 558611903442*Q ^ 2 + 478368612992*Q*Z ^ 2 + 1180179468880*Q*Z - 140867363200*Q - 778619676928*Z ^ 3 + 16611680163904*Z ^ 2 + 8008276594172*Z + 27514728750 := by
    ring
  linarith

lemma c22_H_nonneg (P Q x y z : ℝ)
    (hP : 0 < P) (hQ : 0 ≤ Q) (hA : 0 < 1 - P - Q) (hPQ : z ^ 2 < P * Q) :
    let A := 1 - P - Q
    let S := A + 2 * Q
    let t := 1 + x
    let D := P * Q - z ^ 2
    let G0 := 3366 * (4 * t - S) ^ 2 - 14712 * A * t ^ 2 - 14712 * A - 2833 * S ^ 2 -
      2833 * A ^ 2 + 4970 * A ^ 2 - 14712 * A * y ^ 2 - 58848 * z * y * t - 8548 * z ^ 2
    let G1 := 14712 * A - 4970 * A ^ 2 + 2833 * S ^ 2 + 19880 * z ^ 2
    0 ≤ D * G0 + (P * y ^ 2 + Q * x ^ 2 - 2 * x * y * z) * G1 := by
  intro A S t D G0 G1
  let d0 := 53856 - 14712 * A
  let f0 := -14712 * A
  let e0 := (-29424 : ℝ)
  let g00 := 2137 * A ^ 2 - 29424 * A + 533 * S ^ 2 - 26928 * S - 8548 * z ^ 2 + 53856
  let g01 := -14712 * A - 13464 * S + 53856
  let d := D * d0 + Q * G1
  let f := D * f0 + P * G1
  let e := z * (D * e0 - G1)
  let a := D * g00
  let b := D * g01
  let c := D * e0 * z
  let Q2 := D * (d0 * f0 - z ^ 2 * e0 ^ 2) +
    G1 * (P * d0 + Q * f0 + 2 * z ^ 2 * e0) + G1 ^ 2
  let Q3 := g00 * Q2 + 2 * g01 * e0 * z ^ 2 * (D * e0 - G1) -
    d * z ^ 2 * e0 ^ 2 - f * g01 ^ 2
  have hH_eq : D * G0 + (P * y ^ 2 + Q * x ^ 2 - 2 * x * y * z) * G1 =
      a + 2 * b * x + 2 * c * y + d * x ^ 2 + 2 * e * x * y + f * y ^ 2 :=
    c22_H_quad_form P Q x y z A S D G1
  have hminors := c22_cholesky_minors_factored P Q z D G1 d0 f0 e0 g00 g01 rfl
  have hD_pos : 0 < D := sub_pos.mpr hPQ
  have hf_pos : 0 < f := c22_f_pos_of_D1 P Q (z ^ 2) hP hQ hA (sq_nonneg z)
  have hQ2_pos : 0 < Q2 :=
    c22_Q2_pos_bridge P Q (z ^ 2) (le_of_lt hP) hQ hA (sq_nonneg z) (le_of_lt hPQ)
  have hQ3_nn : 0 ≤ Q3 :=
    c22_Q3_nonneg_bridge P Q (z ^ 2) (le_of_lt hP) hQ (le_of_lt hA) (sq_nonneg z) (le_of_lt hPQ)
  have hM2_pos : 0 < d * f - e ^ 2 := by
    rw [hminors.1]
    exact mul_pos hD_pos hQ2_pos
  have hM3_nn : 0 ≤ a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2 := by
    rw [hminors.2]
    exact mul_nonneg (sq_nonneg D) hQ3_nn
  have hchol := c21_cholesky_3x3 a b c d e f x y
  have hrhs_nn : 0 ≤ f * (d * f - e ^ 2) *
      (a + 2 * b * x + 2 * c * y + d * x ^ 2 + 2 * e * x * y + f * y ^ 2) := by
    rw [hchol]
    have h1 : 0 ≤ (d * f - e ^ 2) * (f * y + e * x + c) ^ 2 :=
      mul_nonneg (le_of_lt hM2_pos) (sq_nonneg _)
    have h2 : 0 ≤ ((d * f - e ^ 2) * x + (f * b - e * c)) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ f * (a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2) :=
      mul_nonneg (le_of_lt hf_pos) hM3_nn
    linarith
  rw [hH_eq]
  exact nonneg_of_mul_nonneg_right hrhs_nn (mul_pos hf_pos hM2_pos)

lemma c22_weighted_purity_num_nonneg (u₁ u₂ u₃ : Fin 3 → ℝ)
    (h1 : c13_normSq3 u₁ < 1) (h2 : c13_normSq3 u₂ < 1) (h3 : c13_normSq3 u₃ < 1) :
    0 ≤ 4225 * c15_N1 u₁ u₂ u₃ + 9940 * c15_N2 u₁ u₂ u₃ -
      19950 * (c15_D_poly u₁ u₂ u₃) ^ 2 := by
  refine c21_weighted_purity_num_of_sym_poly (c21_sym_poly_nonneg_of_strict ?_) u₁ u₂ u₃ h1 h2 h3
  intro P Q R x y z hP hQ _hR hA _hB _hAz _hPR hPQ _hQR hGram
  have hH := c22_H_nonneg P Q x y z hP hQ hA hPQ
  have hDG := c21_D_mul_G_ge_H P Q R x y z (le_of_lt hP) hQ (le_of_lt hA) hGram
  exact nonneg_of_mul_nonneg_right (le_trans hH hDG) (sub_pos.mpr hPQ)

theorem qte_bmix_single_copy_upper :
    squareCroftonSup Bmix ≤ (221 : ℝ) / 100 :=
  c20_bmix_single_copy_upper_of_num c22_weighted_purity_num_nonneg

theorem qte_bmix_refutes_target_3 :
    ¬ (∀ (d₁ d₂ : Fin 4 → ℕ) (T : Tensor 4 d₁) (U : Tensor 4 d₂),
        T ≠ 0 → U ≠ 0 →
        squareCroftonSup (tensorProd T U) =
          squareCroftonSup T + squareCroftonSup U) :=
  c20_bmix_refutes_target_3_of_num c22_weighted_purity_num_nonneg

def c23_combineEquiv {n : ℕ} {dim : Fin n → ℕ} (L : Finset (Fin n)) :
    (((s : {s : Fin n // s ∈ L}) → Fin (dim s.1)) ×
     ((s : {s : Fin n // s ∉ L}) → Fin (dim s.1))) ≃
    ((s : Fin n) → Fin (dim s)) where
  toFun p := flattenIdx L p.1 p.2
  invFun idx := (fun s => idx s.1, fun s => idx s.1)
  left_inv p := Prod.ext (funext fun s => dite_eq_left s.2) (funext fun s => dite_eq_right s.2)
  right_inv idx := funext fun s => by
    by_cases hs : s ∈ L
    · exact dite_eq_left hs
    · exact dite_eq_right hs

lemma c23_tensorProd_ne_zero {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    {T : Tensor n d₁} {U : Tensor n d₂} (hT : T ≠ 0) (hU : U ≠ 0) :
    tensorProd T U ≠ 0 := by
  have h1 : ∃ i, T i ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (funext h)
  have h2 : ∃ j, U j ≠ 0 := by
    by_contra h
    push Not at h
    exact hU (funext h)
  rcases h1 with ⟨i, hi⟩
  rcases h2 with ⟨j, hj⟩
  intro h0
  have hval := congr_fun h0 (fun s => finProdFinEquiv (i s, j s))
  simp only [tensorProd, Equiv.symm_apply_apply, Pi.zero_apply] at hval
  exact mul_ne_zero hi hj hval

lemma c23_flattening_ne_zero {n : ℕ} {dim : Fin n → ℕ}
    {T : Tensor n dim} (hT : T ≠ 0) (L : Finset (Fin n)) :
    flattening T L ≠ 0 := by
  intro h0
  apply hT
  funext idx
  have h1 := congr_fun (congr_fun h0 (fun s => idx s.1)) (fun s => idx s.1)
  have h2 : flattenIdx L (fun s => idx s.1) (fun s => idx s.1) = idx :=
    (c23_combineEquiv L).right_inv idx
  simpa only [flattening, h2, Matrix.zero_apply, Pi.zero_apply] using h1

lemma c23_mulVec_single_apply {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix α β ℂ) (a : α) (b : β) :
    M.mulVec (Pi.single b (1 : ℂ)) a = M a b := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single b]
  · simp only [Pi.single_eq_same, mul_one]
  · intro j _ hjb
    rw [Pi.single_eq_of_ne hjb, mul_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

lemma c23_matrix_rank_pos {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {M : Matrix α β ℂ} (hM : M ≠ 0) :
    1 ≤ M.rank := by
  have hex : ∃ a b, M a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hM (Matrix.ext h)
  rcases hex with ⟨a, b, hab⟩
  let w : LinearMap.range M.mulVecLin :=
    ⟨M.mulVecLin (Pi.single b (1 : ℂ)), LinearMap.mem_range_self _ _⟩
  have hw : w ≠ 0 := by
    intro h0
    have hvec : M.mulVec (Pi.single b (1 : ℂ)) = 0 := congr_arg Subtype.val h0
    have ha : M.mulVec (Pi.single b (1 : ℂ)) a = 0 := congr_fun hvec a
    rw [c23_mulVec_single_apply] at ha
    exact hab ha
  let f : ℂ →ₗ[ℂ] LinearMap.range M.mulVecLin := LinearMap.toSpanSingleton ℂ _ w
  have hf : Function.Injective f := by
    intro c₁ c₂ hEq
    have hsub : (c₁ - c₂) • w = 0 := by
      calc (c₁ - c₂) • w = f (c₁ - c₂) := rfl
        _ = f c₁ - f c₂ := map_sub f c₁ c₂
        _ = 0 := sub_eq_zero.mpr hEq
    rcases smul_eq_zero.mp hsub with hc | hw0
    · exact sub_eq_zero.mp hc
    · exact absurd hw0 hw
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_self] at hle
  exact hle

lemma c23_cutRank_pos {n : ℕ} {dim : Fin n → ℕ}
    {T : Tensor n dim} (hT : T ≠ 0) (L : Finset (Fin n)) :
    1 ≤ cutRank T L :=
  c23_matrix_rank_pos (c23_flattening_ne_zero hT L)

def c23_blockMat {n : ℕ} {dim : Fin n → ℕ}
    (A : (s : Fin n) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (P : Fin n → Prop) [DecidablePred P] :
    Matrix ((s : {s : Fin n // P s}) → Fin (dim s.1))
           ((s : {s : Fin n // P s}) → Fin (dim s.1)) ℂ :=
  fun a b => ∏ s : {s : Fin n // P s}, A s.1 (a s) (b s)

lemma c23_flattening_localFilterAct {n : ℕ} {dim : Fin n → ℕ}
    (A : (s : Fin n) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (T : Tensor n dim) (L : Finset (Fin n)) :
    flattening (localFilterAct A T) L =
      c23_blockMat A (· ∈ L) * flattening T L * (c23_blockMat A (· ∉ L)).transpose := by
  ext a b
  change (∑ j : (∀ s : Fin n, Fin (dim s)),
      (∏ s : Fin n, A s (flattenIdx L a b s) (j s)) * T j) =
    ∑ b', (∑ a', c23_blockMat A (· ∈ L) a a' * flattening T L a' b') *
      c23_blockMat A (· ∉ L) b b'
  rw [← Equiv.sum_comp (c23_combineEquiv L), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have hprod :
      (∏ s : Fin n, A s (flattenIdx L a b s) (flattenIdx L a' b' s)) =
      c23_blockMat A (· ∈ L) a a' * c23_blockMat A (· ∉ L) b b' := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun s : Fin n => s ∈ L)]
    congr 1
    · refine Finset.prod_congr rfl fun s _ => ?_
      simp only [flattenIdx, dite_eq_left s.2]
    · refine Finset.prod_congr rfl fun s _ => ?_
      simp only [flattenIdx, dite_eq_right s.2]
  change (∏ s : Fin n, A s (flattenIdx L a b s) (flattenIdx L a' b' s)) *
      T (flattenIdx L a' b') =
    c23_blockMat A (· ∈ L) a a' * T (flattenIdx L a' b') * c23_blockMat A (· ∉ L) b b'
  rw [hprod]
  ring

lemma c23_cutRank_localFilterAct_le {n : ℕ} {dim : Fin n → ℕ}
    (A : (s : Fin n) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (T : Tensor n dim) (L : Finset (Fin n)) :
    cutRank (localFilterAct A T) L ≤ cutRank T L := by
  rw [cutRank, c23_flattening_localFilterAct]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

lemma c23_cutRankBound_localFilterAct_le {dim : Fin 4 → ℕ}
    (A : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (T : Tensor 4 dim) (hAT : localFilterAct A T ≠ 0) :
    squareCutRankBound (localFilterAct A T) ≤ squareCutRankBound T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcut : ∀ L : Finset (Fin 4),
      Real.log (cutRank (localFilterAct A T) L : ℝ) / Real.log 2 ≤
        Real.log (cutRank T L : ℝ) / Real.log 2 := fun L => by
    have hpos : (0 : ℝ) < (cutRank (localFilterAct A T) L : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (c23_cutRank_pos hAT L))
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hpos (Nat.cast_le.mpr (c23_cutRank_localFilterAct_le A T L)))
      (le_of_lt hlog2)
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by
    have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  unfold squareCutRankBound
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (hcut {0}) (hcut {1})) (hcut {2})) (hcut {3})) hw1)
    (mul_le_mul_of_nonneg_left (add_le_add (hcut {0, 1}) (hcut {1, 2})) hw2)

lemma c23_rank_submatrix_equiv {α α' β β' : Type*}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (M : Matrix α β ℂ) (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (M.submatrix e₁ e₂).rank = M.rank := by
  let L₁ : (α → ℂ) ≃ₗ[ℂ] (α' → ℂ) :=
    { toFun := fun f a' => f (e₁ a')
      invFun := fun g a => g (e₁.symm a)
      left_inv := fun f => funext fun a => by simp only [Equiv.apply_symm_apply]
      right_inv := fun g => funext fun a' => by simp only [Equiv.symm_apply_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : LinearMap.range (M.submatrix e₁ e₂).mulVecLin =
      Submodule.map L₁.toLinearMap (LinearMap.range M.mulVecLin) := by
    ext g
    constructor
    · rintro ⟨v', rfl⟩
      refine ⟨M.mulVec (fun b => v' (e₂.symm b)), ⟨_, rfl⟩, ?_⟩
      ext a'
      change (∑ b : β, M (e₁ a') b * v' (e₂.symm b)) = ∑ b' : β', M (e₁ a') (e₂ b') * v' b'
      rw [← Equiv.sum_comp e₂]
      refine Finset.sum_congr rfl fun b' _ => ?_
      simp only [Equiv.symm_apply_apply]
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨fun b' => v (e₂ b'), ?_⟩
      ext a'
      change (∑ b' : β', M (e₁ a') (e₂ b') * v (e₂ b')) = ∑ b : β, M (e₁ a') b * v b
      exact Equiv.sum_comp e₂ (fun b => M (e₁ a') b * v b)
  change Module.finrank ℂ (LinearMap.range (M.submatrix e₁ e₂).mulVecLin) =
    Module.finrank ℂ (LinearMap.range M.mulVecLin)
  rw [hrange]
  exact (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective L₁.toLinearMap L₁.injective (LinearMap.range M.mulVecLin))).symm

lemma c23_kronecker_mulVec_outer {α₁ β₁ α₂ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (M : Matrix α₁ β₁ ℂ) (N : Matrix α₂ β₂ ℂ) (x₁ : β₁ → ℂ) (x₂ : β₂ → ℂ) :
    (Matrix.kroneckerMap (· * ·) M N).mulVec (fun q => x₁ q.1 * x₂ q.2) =
      fun p => M.mulVec x₁ p.1 * N.mulVec x₂ p.2 := by
  funext ⟨a₁, a₂⟩
  change ∑ q : β₁ × β₂, (M a₁ q.1 * N a₂ q.2) * (x₁ q.1 * x₂ q.2) =
    (∑ j₁ : β₁, M a₁ j₁ * x₁ j₁) * (∑ j₂ : β₂, N a₂ j₂ * x₂ j₂)
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  ring

lemma c23_rank_kroneckerMap {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype β₁] [DecidableEq β₁]
    [Fintype α₂] [DecidableEq α₂] [Fintype β₂] [DecidableEq β₂]
    (M : Matrix α₁ β₁ ℂ) (N : Matrix α₂ β₂ ℂ) :
    (Matrix.kroneckerMap (· * ·) M N).rank = M.rank * N.rank := by
  let W₁ := LinearMap.range M.mulVecLin
  let W₂ := LinearMap.range N.mulVecLin
  let W := LinearMap.range (Matrix.kroneckerMap (· * ·) M N).mulVecLin
  let b₁ := Module.finBasis ℂ W₁
  let b₂ := Module.finBasis ℂ W₂
  let v : Fin M.rank × Fin N.rank → (α₁ × α₂ → ℂ) :=
    fun p x => (b₁ p.1 : α₁ → ℂ) x.1 * (b₂ p.2 : α₂ → ℂ) x.2
  have hv_mem : ∀ p, v p ∈ W := by
    rintro ⟨i, j⟩
    rcases (b₁ i).2 with ⟨x₁, hx₁⟩
    rcases (b₂ j).2 with ⟨x₂, hx₂⟩
    refine ⟨fun q => x₁ q.1 * x₂ q.2, ?_⟩
    change (Matrix.kroneckerMap (· * ·) M N).mulVec (fun q => x₁ q.1 * x₂ q.2) = v (i, j)
    rw [c23_kronecker_mulVec_outer]
    funext ⟨a₁, a₂⟩
    exact congrArg₂ (· * ·) (congr_fun hx₁ a₁) (congr_fun hx₂ a₂)
  have hW_eq : W = Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      have hdecomp : (Matrix.kroneckerMap (· * ·) M N).mulVecLin z =
          ∑ q : β₁ × β₂, z q • (fun x : α₁ × α₂ => M x.1 q.1 * N x.2 q.2) := by
        ext ⟨a₁, a₂⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun q _ => mul_comm _ _
      rw [hdecomp]
      refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
      have hcol₁ : (fun a₁ => M a₁ q.1) ∈ W₁ :=
        ⟨Pi.single q.1 (1 : ℂ), funext fun a₁ => c23_mulVec_single_apply M a₁ q.1⟩
      have hcol₂ : (fun a₂ => N a₂ q.2) ∈ W₂ :=
        ⟨Pi.single q.2 (1 : ℂ), funext fun a₂ => c23_mulVec_single_apply N a₂ q.2⟩
      let r₁ := b₁.repr ⟨fun a₁ => M a₁ q.1, hcol₁⟩
      let r₂ := b₂.repr ⟨fun a₂ => N a₂ q.2, hcol₂⟩
      have hsum₁ : (fun a₁ => M a₁ q.1) = ∑ i : Fin M.rank, r₁ i • (b₁ i : α₁ → ℂ) := by
        have h := congr_arg Subtype.val (b₁.sum_repr ⟨fun a₁ => M a₁ q.1, hcol₁⟩)
        rw [Submodule.coe_sum] at h
        dsimp only [r₁]
        exact h.symm.trans (Finset.sum_congr rfl fun i _ => SetLike.val_smul _ _ (b₁ i))
      have hsum₂ : (fun a₂ => N a₂ q.2) = ∑ j : Fin N.rank, r₂ j • (b₂ j : α₂ → ℂ) := by
        have h := congr_arg Subtype.val (b₂.sum_repr ⟨fun a₂ => N a₂ q.2, hcol₂⟩)
        rw [Submodule.coe_sum] at h
        dsimp only [r₂]
        exact h.symm.trans (Finset.sum_congr rfl fun j _ => SetLike.val_smul _ _ (b₂ j))
      have houter : (fun x : α₁ × α₂ => M x.1 q.1 * N x.2 q.2) =
          ∑ p : Fin M.rank × Fin N.rank, (r₁ p.1 * r₂ p.2) • v p := by
        funext ⟨a₁, a₂⟩
        rw [congr_fun hsum₁ a₁, congr_fun hsum₂ a₂]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [v]
        ring
      rw [houter]
      exact Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact hv_mem p
  have hv_indep : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨i, j⟩
    have hcoeff : ∀ a₂ : α₂, ∑ j' : Fin N.rank, g (i, j') * (b₂ j' : α₂ → ℂ) a₂ = 0 := by
      intro a₂
      let c : Fin M.rank → ℂ := fun i' => ∑ j' : Fin N.rank, g (i', j') * (b₂ j' : α₂ → ℂ) a₂
      have hc0 : ∑ i' : Fin M.rank, c i' • b₁ i' = 0 := by
        apply Subtype.ext
        funext a₁
        have hval := congr_fun hg (a₁, a₂)
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hval ⊢
        rw [Fintype.sum_prod_type] at hval
        rw [← hval]
        refine Finset.sum_congr rfl fun i' _ => ?_
        dsimp only [c, v]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j' _ => ?_
        ring
      exact Fintype.linearIndependent_iff.mp b₁.linearIndependent c hc0 i
    have hj0 : ∑ j' : Fin N.rank, g (i, j') • b₂ j' = 0 := by
      apply Subtype.ext
      funext a₂
      simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] using hcoeff a₂
    exact Fintype.linearIndependent_iff.mp b₂.linearIndependent (fun j' => g (i, j')) hj0 j
  change Module.finrank ℂ W = M.rank * N.rank
  rw [hW_eq, finrank_span_eq_card hv_indep, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

def c23_prodEquiv {n : ℕ} {d₁ d₂ : Fin n → ℕ} (P : Fin n → Prop) :
    ((s : {s : Fin n // P s}) → Fin (d₁ s.1 * d₂ s.1)) ≃
      (((s : {s : Fin n // P s}) → Fin (d₁ s.1)) ×
       ((s : {s : Fin n // P s}) → Fin (d₂ s.1))) where
  toFun f := (fun s => (finProdFinEquiv.symm (f s)).1, fun s => (finProdFinEquiv.symm (f s)).2)
  invFun p s := finProdFinEquiv (p.1 s, p.2 s)
  left_inv f := funext fun s => by simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv p := Prod.ext
    (funext fun s => by simp only [Equiv.symm_apply_apply])
    (funext fun s => by simp only [Equiv.symm_apply_apply])

lemma c23_flattening_tensorProd {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (T : Tensor n d₁) (U : Tensor n d₂) (L : Finset (Fin n)) :
    flattening (tensorProd T U) L =
      (Matrix.kroneckerMap (· * ·) (flattening T L) (flattening U L)).submatrix
        (c23_prodEquiv (· ∈ L)) (c23_prodEquiv (· ∉ L)) := by
  ext a b
  simp only [flattening, tensorProd, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  congr 1
  · congr 1
    funext s
    by_cases hs : s ∈ L
    · simp only [flattenIdx, dite_eq_left hs, c23_prodEquiv, Equiv.coe_fn_mk]
    · simp only [flattenIdx, dite_eq_right hs, c23_prodEquiv, Equiv.coe_fn_mk]
  · congr 1
    funext s
    by_cases hs : s ∈ L
    · simp only [flattenIdx, dite_eq_left hs, c23_prodEquiv, Equiv.coe_fn_mk]
    · simp only [flattenIdx, dite_eq_right hs, c23_prodEquiv, Equiv.coe_fn_mk]

lemma c23_cutRank_tensorProd {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (T : Tensor n d₁) (U : Tensor n d₂) (L : Finset (Fin n)) :
    cutRank (tensorProd T U) L = cutRank T L * cutRank U L := by
  rw [cutRank, c23_flattening_tensorProd, c23_rank_submatrix_equiv, c23_rank_kroneckerMap]
  rfl

lemma c23_log_cutRank_tensorProd {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (T : Tensor n d₁) (U : Tensor n d₂) (hT : T ≠ 0) (hU : U ≠ 0) (L : Finset (Fin n)) :
    Real.log (cutRank (tensorProd T U) L : ℝ) / Real.log 2 =
      Real.log (cutRank T L : ℝ) / Real.log 2 +
      Real.log (cutRank U L : ℝ) / Real.log 2 := by
  rw [c23_cutRank_tensorProd, Nat.cast_mul, Real.log_mul]
  · ring
  · exact Nat.cast_ne_zero.mpr (by have := c23_cutRank_pos hT L; omega)
  · exact Nat.cast_ne_zero.mpr (by have := c23_cutRank_pos hU L; omega)

lemma c23_cutRankBound_tensorProd {d₁ d₂ : Fin 4 → ℕ}
    (T : Tensor 4 d₁) (U : Tensor 4 d₂) (hT : T ≠ 0) (hU : U ≠ 0) :
    squareCutRankBound (tensorProd T U) = squareCutRankBound T + squareCutRankBound U := by
  unfold squareCutRankBound
  simp only [c23_log_cutRank_tensorProd T U hT hU]
  ring

lemma c23_hermitian_entropy_le_log_finrank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnn : ∀ i, 0 ≤ hA.eigenvalues i)
    (hsum : ∑ i, hA.eigenvalues i = 1)
    (W : Submodule ℂ (ι → ℂ)) (hW : ∀ v : ι → ℂ, A.mulVec v ∈ W) :
    (-∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) / Real.log 2) ≤
      Real.log (Module.finrank ℂ W : ℝ) / Real.log 2 := by
  let S : Finset ι := Finset.univ.filter (fun i => 0 < hA.eigenvalues i)
  have hcard_le : S.card ≤ Module.finrank ℂ W :=
    c3_hermitian_support_card_le_finrank hA W hW
  have hsum_S : ∑ i ∈ S, hA.eigenvalues i = 1 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hnot : ¬ (0 < hA.eigenvalues i) := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
    linarith [hnn i]
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hcard0 : S.card = 0 := by omega
    have hEmpty : S = ∅ := Finset.card_eq_zero.mp hcard0
    rw [hEmpty, Finset.sum_empty] at hsum_S
    norm_num at hsum_S
  have hk_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  have hent_S : ∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) =
      ∑ i ∈ S, hA.eigenvalues i * Real.log (hA.eigenvalues i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hnot : ¬ (0 < hA.eigenvalues i) := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
    have hzero : hA.eigenvalues i = 0 := by linarith [hnn i]
    rw [hzero, zero_mul]
  have hterm : ∀ i ∈ S,
      -(hA.eigenvalues i * Real.log (hA.eigenvalues i)) ≤
        hA.eigenvalues i * Real.log (S.card : ℝ) + (1 / (S.card : ℝ) - hA.eigenvalues i) := by
    intro i hi
    have hp : 0 < hA.eigenvalues i := (Finset.mem_filter.mp hi).2
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hk_pos hp))
    rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hk_pos) (ne_of_gt hp)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp)
    have hcancel : hA.eigenvalues i * (((S.card : ℝ) * hA.eigenvalues i)⁻¹ - 1) =
        1 / (S.card : ℝ) - hA.eigenvalues i := by
      field_simp [ne_of_gt hp, ne_of_gt hk_pos]
    rw [hcancel] at hmul
    linarith
  have hnat_log : -∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) ≤ Real.log (S.card : ℝ) := by
    rw [hent_S, ← Finset.sum_neg_distrib]
    calc
      ∑ i ∈ S, -(hA.eigenvalues i * Real.log (hA.eigenvalues i))
          ≤ ∑ i ∈ S, (hA.eigenvalues i * Real.log (S.card : ℝ) +
              (1 / (S.card : ℝ) - hA.eigenvalues i)) := Finset.sum_le_sum hterm
      _ = (∑ i ∈ S, hA.eigenvalues i) * Real.log (S.card : ℝ) +
            ((S.card : ℝ) * (1 / (S.card : ℝ)) - ∑ i ∈ S, hA.eigenvalues i) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul]
      _ = Real.log (S.card : ℝ) := by
          rw [hsum_S, one_mul, mul_one_div_cancel (ne_of_gt hk_pos), sub_self, add_zero]
  have hlog_le : -∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) ≤
      Real.log (Module.finrank ℂ W : ℝ) :=
    hnat_log.trans (Real.log_le_log hk_pos (Nat.cast_le.mpr hcard_le))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : (-∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) / Real.log 2) =
      (-∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i)) / Real.log 2 := by
    rw [← Finset.sum_div, neg_div]
  rw [hdiv]
  exact div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2)

lemma c23_cutRankBound_nonneg {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) :
    0 ≤ squareCutRankBound T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcut : ∀ L : Finset (Fin 4),
      0 ≤ Real.log (cutRank T L : ℝ) / Real.log 2 := fun L => by
    have h1 : (1 : ℝ) ≤ (cutRank T L : ℝ) := by
      rw [← Nat.cast_one]
      exact Nat.cast_le.mpr (c23_cutRank_pos hT L)
    exact div_nonneg (Real.log_nonneg h1) (le_of_lt hlog2)
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by
    have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  unfold squareCutRankBound
  exact add_nonneg
    (mul_nonneg hw1
      (add_nonneg (add_nonneg (add_nonneg (hcut {0}) (hcut {1})) (hcut {2})) (hcut {3})))
    (mul_nonneg hw2 (add_nonneg (hcut {0, 1}) (hcut {1, 2})))

lemma c23_scaled_gram_mulVec_mem_range {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) (c : ℂ) (v : α → ℂ) :
    (c • (M * M.conjTranspose)).mulVec v ∈ LinearMap.range M.mulVecLin := by
  refine ⟨fun b => c * ∑ a' : α, M.conjTranspose b a' * v a', ?_⟩
  funext a
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Matrix.mul_apply, smul_eq_mul]
  have h1 : ∀ b : β, M a b * (c * ∑ a' : α, M.conjTranspose b a' * v a') =
      ∑ a' : α, c * (M a b * M.conjTranspose b a') * v a' := fun b => by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    ring
  have h2 : ∀ a' : α, (c * ∑ b : β, M a b * M.conjTranspose b a') * v a' =
      ∑ b : β, c * (M a b * M.conjTranspose b a') * v a' := fun a' => by
    rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [h1, h2]
  exact Finset.sum_comm

lemma c23_scaled_gram_entropy_le_log_rank {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℂ) (c : ℂ)
    {ρ : Matrix α α ℂ} (hρ_eq : ρ = c • (M * M.conjTranspose))
    (hρ : ρ.IsHermitian)
    (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (hsum : ∑ i, hρ.eigenvalues i = 1) :
    (-∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) / Real.log 2) ≤
      Real.log (M.rank : ℝ) / Real.log 2 := by
  have hW : ∀ v : α → ℂ, ρ.mulVec v ∈ LinearMap.range M.mulVecLin := fun v => by
    rw [hρ_eq]
    exact c23_scaled_gram_mulVec_mem_range M c v
  exact c23_hermitian_entropy_le_log_finrank hρ hnn hsum (LinearMap.range M.mulVecLin) hW

lemma c23_qte_reg_le_of_pow_bound {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0)
    (C : ℝ)
    (hbound : ∀ k : ℕ, 1 ≤ k → squareCroftonSup (tensorPow4 T k) ≤ (k : ℝ) * C) :
    qte_regSquareCroftonPrice T ≤ C := by
  refine le_of_tendsto (qte_reg_exists hT) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun k hk => ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hdiv := div_le_div_of_nonneg_right (hbound k hk) (le_of_lt hkpos)
  rw [mul_comm (k : ℝ) C, mul_div_cancel_right₀ C (ne_of_gt hkpos)] at hdiv
  exact hdiv

lemma c23_le_qte_reg_of_pow_bound {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0)
    (C : ℝ)
    (hbound : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * C ≤ squareCroftonSup (tensorPow4 T k)) :
    C ≤ qte_regSquareCroftonPrice T := by
  refine ge_of_tendsto (qte_reg_exists hT) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun k hk => ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hdiv := div_le_div_of_nonneg_right (hbound k hk) (le_of_lt hkpos)
  rw [mul_comm (k : ℝ) C, mul_div_cancel_right₀ C (ne_of_gt hkpos)] at hdiv
  exact hdiv

lemma c23_matrix_rank_le_card_rows {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℂ) :
    M.rank ≤ Fintype.card α := by
  change Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ Fintype.card α
  calc Module.finrank ℂ (LinearMap.range M.mulVecLin)
      ≤ Module.finrank ℂ (α → ℂ) := Submodule.finrank_le _
    _ = Fintype.card α := by rw [Module.finrank_pi]

lemma c23_cutRank_le_card_left {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) :
    cutRank T L ≤ Fintype.card ((s : {s : Fin n // s ∈ L}) → Fin (dim s.1)) :=
  c23_matrix_rank_le_card_rows (flattening T L)

lemma c24_localFilterAct_id {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) :
    localFilterAct (fun _ => (1 : Matrix _ _ ℂ)) T = T := by
  funext i
  change ∑ j, (∏ s : Fin n, (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (i s) (j s)) * T j = T i
  have hprod : ∀ j : (s : Fin n) → Fin (dim s),
      (∏ s : Fin n, (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (i s) (j s)) =
        if j = i then 1 else 0 := by
    intro j
    by_cases h : j = i
    · subst h
      simp only [Matrix.one_apply_eq, Finset.prod_const_one, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      obtain ⟨s, hs⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ s) (Matrix.one_apply_ne (Ne.symm hs))
  simp only [hprod, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']

lemma c24_cutEntropy_nonneg {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) (L : Finset (Fin n)) :
    0 ≤ cutEntropy T L := by
  unfold cutEntropy
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro i _
  have h0 : 0 ≤ (reducedDensityMatrix_isHermitian T L).eigenvalues i :=
    c3_reducedDensityMatrix_eigenvalues_nonneg T L i
  have h1 : (reducedDensityMatrix_isHermitian T L).eigenvalues i ≤ 1 :=
    c4_reducedDensityMatrix_eigenvalues_le_one_any T L i
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hlog2)
  rcases eq_or_lt_of_le h0 with hzero | hpos
  · rw [← hzero, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos (le_of_lt hpos) h1)

lemma c24_cutEntropy_of_rdm_uniform {dim : Fin 4 → ℕ} (T : Tensor 4 dim)
    (L : Finset (Fin 4))
    (hρ : reducedDensityMatrix T L =
      ((Fintype.card ((s : {s : Fin 4 // s ∈ L}) → Fin (dim s.1)) : ℂ)⁻¹) • 1) :
    cutEntropy T L =
      Real.log (Fintype.card ((s : {s : Fin 4 // s ∈ L}) → Fin (dim s.1)) : ℝ) / Real.log 2 := by
  unfold cutEntropy
  set α := (s : {s : Fin 4 // s ∈ L}) → Fin (dim s.1)
  set d : ℕ := Fintype.card α
  set c : ℝ := (d : ℝ)⁻¹
  have hcp : (reducedDensityMatrix T L).charpoly =
      ∏ _k : α, (Polynomial.X - Polynomial.C (c : ℂ)) := by
    have hdiag : reducedDensityMatrix T L = Matrix.diagonal (fun _ : α => (c : ℂ)) := by
      rw [hρ]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Matrix.diagonal_apply_eq, c, Complex.ofReal_inv, Complex.ofReal_natCast]
      · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
          Matrix.diagonal_apply_ne _ hij]
    rw [hdiag, Matrix.charpoly_diagonal]
  have hsum := c3_sum_eigenvalues_eq_of_charpoly (reducedDensityMatrix_isHermitian T L)
    (fun _ : α => c) hcp (fun x => x * Real.log x / Real.log 2)
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hd : d = 0
  · simp only [c, hd, Nat.cast_zero, inv_zero, Real.log_zero, zero_div, mul_zero, neg_zero]
  · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hcancel : (d : ℝ) * (c * Real.log c / Real.log 2) = Real.log c / Real.log 2 := by
      dsimp only [c]
      field_simp [hd_ne]
    rw [hcancel]
    simp only [c, Real.log_inv, neg_div, neg_neg]

lemma c24_cutEntropy_zero {dim : Fin 4 → ℕ} (L : Finset (Fin 4)) :
    cutEntropy (0 : Tensor 4 dim) L = 0 := by
  unfold cutEntropy
  set α := (s : {s : Fin 4 // s ∈ L}) → Fin (dim s.1)
  have hcp : (reducedDensityMatrix (0 : Tensor 4 dim) L).charpoly =
      ∏ _k : α, (Polynomial.X - Polynomial.C (((0 : ℝ) : ℂ))) := by
    have hdiag : reducedDensityMatrix (0 : Tensor 4 dim) L =
        Matrix.diagonal (fun _ : α => (((0 : ℝ) : ℂ))) := by
      rw [c4_reducedDensityMatrix_zero]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.zero_apply, Matrix.diagonal_apply_eq, Complex.ofReal_zero]
      · simp only [Matrix.zero_apply, Matrix.diagonal_apply_ne _ hij]
    rw [hdiag, Matrix.charpoly_diagonal]
  have hsum := c3_sum_eigenvalues_eq_of_charpoly
    (reducedDensityMatrix_isHermitian (0 : Tensor 4 dim) L)
    (fun _ : α => (0 : ℝ)) hcp (fun x => x * Real.log x / Real.log 2)
  rw [hsum]
  simp only [zero_mul, zero_div, Finset.sum_const_zero, neg_zero]

lemma c24_cutEntropy_le_log_cutRank {dim : Fin 4 → ℕ} (U : Tensor 4 dim)
    (hU : U ≠ 0) (L : Finset (Fin 4)) :
    cutEntropy U L ≤ Real.log (cutRank U L : ℝ) / Real.log 2 := by
  unfold cutEntropy cutRank
  have hnorm : 0 ≤ tensorNormSq U := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hρ_eq : reducedDensityMatrix U L =
      ((tensorNormSq U : ℂ)⁻¹) • (flattening U L * (flattening U L).conjTranspose) := by
    ext a₁ a₂
    simp only [reducedDensityMatrix, normalizeTensor, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (U (combineIdx L a₁ b) / (Real.sqrt (tensorNormSq U) : ℂ)) *
        star (U (combineIdx L a₂ b) / (Real.sqrt (tensorNormSq U) : ℂ)) =
      (tensorNormSq U : ℂ)⁻¹ * (U (combineIdx L a₁ b) * star (U (combineIdx L a₂ b)))
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hnorm, div_eq_inv_mul]
  exact c23_scaled_gram_entropy_le_log_rank (flattening U L) ((tensorNormSq U : ℂ)⁻¹)
    hρ_eq (reducedDensityMatrix_isHermitian U L)
    (c3_reducedDensityMatrix_eigenvalues_nonneg U L)
    (c3_reducedDensityMatrix_eigenvalues_sum U hU L)

lemma c24_squareCroftonEntropy_le_cutRankBound {dim : Fin 4 → ℕ}
    (U : Tensor 4 dim) (hU : U ≠ 0) :
    squareCroftonEntropy U ≤ squareCutRankBound U := by
  unfold squareCroftonEntropy squareCutRankBound
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by
    have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have h0 := c24_cutEntropy_le_log_cutRank U hU {0}
  have h1 := c24_cutEntropy_le_log_cutRank U hU {1}
  have h2 := c24_cutEntropy_le_log_cutRank U hU {2}
  have h3 := c24_cutEntropy_le_log_cutRank U hU {3}
  have h01 := c24_cutEntropy_le_log_cutRank U hU {0, 1}
  have h12 := c24_cutEntropy_le_log_cutRank U hU {1, 2}
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hw1)
    (mul_le_mul_of_nonneg_left (by linarith) hw2)

lemma c24_squareCroftonPrice_le_cutRankBound {dim : Fin 4 → ℕ}
    (T : Tensor 4 dim) (hT : T ≠ 0) :
    squareCroftonSup T ≤ squareCutRankBound T := by
  unfold squareCroftonSup
  refine csSup_le ⟨squareCroftonEntropy T, fun _ => 1, fun _ => isUnit_one,
    by rw [c24_localFilterAct_id]⟩ ?_
  rintro v ⟨A, _, rfl⟩
  by_cases hAT : localFilterAct A T = 0
  · rw [hAT]
    have hzero : squareCroftonEntropy (0 : Tensor 4 dim) = 0 := by
      unfold squareCroftonEntropy
      simp only [c24_cutEntropy_zero, add_zero, mul_zero]
    rw [hzero]
    exact c23_cutRankBound_nonneg hT
  · exact le_trans (c24_squareCroftonEntropy_le_cutRankBound _ hAT)
      (c23_cutRankBound_localFilterAct_le A T hAT)

lemma c24_squareCroftonEntropy_le_squareCroftonPrice {dim : Fin 4 → ℕ}
    (T : Tensor 4 dim) (hT : T ≠ 0) :
    squareCroftonEntropy T ≤ squareCroftonSup T := by
  unfold squareCroftonSup
  refine le_csSup ?_ ⟨fun _ => 1, fun _ => isUnit_one, by rw [c24_localFilterAct_id]⟩
  refine ⟨squareCutRankBound T, ?_⟩
  rintro v ⟨A, _, rfl⟩
  by_cases hAT : localFilterAct A T = 0
  · rw [hAT]
    have hzero : squareCroftonEntropy (0 : Tensor 4 dim) = 0 := by
      unfold squareCroftonEntropy
      simp only [c24_cutEntropy_zero, add_zero, mul_zero]
    rw [hzero]
    exact c23_cutRankBound_nonneg hT
  · exact le_trans (c24_squareCroftonEntropy_le_cutRankBound _ hAT)
      (c23_cutRankBound_localFilterAct_le A T hAT)

lemma c24_diagonal_one_ne_zero : (diagonal 4 1 : Tensor 4 (fun _ => 1)) ≠ 0 := by
  intro h
  have h0 : diagonal 4 1 (fun _ : Fin 4 => (0 : Fin 1)) = 0 := by rw [h]; rfl
  dsimp only [diagonal] at h0
  split_ifs at h0
  · exact one_ne_zero h0
  · next h' => exact h' (fun _ _ => rfl)

lemma c24_tensorPow_ne_zero {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (hT : T ≠ 0) :
    ∀ k : ℕ, tensorPow4 T k ≠ 0
  | 0 => c24_diagonal_one_ne_zero
  | k + 1 => c23_tensorProd_ne_zero (c24_tensorPow_ne_zero T hT k) hT

lemma c24_log_cutRank_diagonal_one (L : Finset (Fin 4)) :
    Real.log (cutRank (diagonal 4 1) L : ℝ) = 0 := by
  have hle : cutRank (diagonal 4 1) L ≤ 1 := by
    unfold cutRank
    have h1 := Matrix.rank_le_card_height (flattening (diagonal 4 1) L)
    simpa only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const_one] using h1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
  · rw [h, Nat.cast_one, Real.log_one]

lemma c24_cutRankBound_diagonal_one :
    squareCutRankBound (diagonal 4 1) = 0 := by
  unfold squareCutRankBound
  simp only [c24_log_cutRank_diagonal_one, zero_div, add_zero, mul_zero]

lemma c24_cutRankBound_tensorPow {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (hT : T ≠ 0) :
    ∀ k : ℕ, squareCutRankBound (tensorPow4 T k) = (k : ℝ) * squareCutRankBound T
  | 0 => by
      rw [Nat.cast_zero, zero_mul]
      exact c24_cutRankBound_diagonal_one
  | k + 1 => by
      change squareCutRankBound (tensorProd (tensorPow4 T k) T) =
        ((k + 1 : ℕ) : ℝ) * squareCutRankBound T
      rw [c23_cutRankBound_tensorProd _ _ (c24_tensorPow_ne_zero T hT k) hT,
        c24_cutRankBound_tensorPow T hT k]
      push_cast
      ring

theorem c24_qte_reg_le_cutRankBound {dim : Fin 4 → ℕ}
    (T : Tensor 4 dim) (hT : T ≠ 0) :
    qte_regSquareCroftonPrice T ≤ squareCutRankBound T := by
  apply c23_qte_reg_le_of_pow_bound hT
  intro k _
  rw [← c24_cutRankBound_tensorPow T hT k]
  exact c24_squareCroftonPrice_le_cutRankBound _ (c24_tensorPow_ne_zero T hT k)

lemma c24_squareCroftonPrice_le_qte_reg {dim : Fin 4 → ℕ}
    (T : Tensor 4 dim) (hT : T ≠ 0) :
    squareCroftonSup T ≤ qte_regSquareCroftonPrice T := by
  have hpow : ∀ k : ℕ, (k : ℝ) * squareCroftonSup T ≤
      squareCroftonSup (tensorPow4 T k) := by
    intro k
    induction k with
    | zero =>
        rw [qte_squareCroftonPrice_pow_zero]
        simp only [Nat.cast_zero, zero_mul, le_refl]
    | succ k ih =>
        have hsub := c5_target_3_established_core.2.2 _ _ (tensorPow4 T k) T
          (c24_tensorPow_ne_zero T hT k) hT
        change ((k + 1 : ℕ) : ℝ) * squareCroftonSup T ≤
          squareCroftonSup (tensorProd (tensorPow4 T k) T)
        push_cast
        rw [add_mul, one_mul]
        linarith
  apply c23_le_qte_reg_of_pow_bound hT
  intro k _
  exact hpow k

lemma c24_squareCroftonEntropy_le_qte_reg {dim : Fin 4 → ℕ}
    (T : Tensor 4 dim) (hT : T ≠ 0) :
    squareCroftonEntropy T ≤ qte_regSquareCroftonPrice T :=
  le_trans (c24_squareCroftonEntropy_le_squareCroftonPrice T hT)
    (c24_squareCroftonPrice_le_qte_reg T hT)

theorem c24_qte_reg_add_of_rank_tight {d₁ d₂ : Fin 4 → ℕ}
    (T : Tensor 4 d₁) (U : Tensor 4 d₂) (hT : T ≠ 0) (hU : U ≠ 0)
    (hT_tight : squareCutRankBound T ≤ qte_regSquareCroftonPrice T)
    (hU_tight : squareCutRankBound U ≤ qte_regSquareCroftonPrice U) :
    qte_regSquareCroftonPrice (tensorProd T U) =
      qte_regSquareCroftonPrice T + qte_regSquareCroftonPrice U := by
  apply le_antisymm
  · have h1 := c24_qte_reg_le_cutRankBound (tensorProd T U) (c23_tensorProd_ne_zero hT hU)
    rw [c23_cutRankBound_tensorProd T U hT hU] at h1
    linarith
  · exact qte_reg_superadd hT hU

lemma c24_cutRank_qubit_singleton_le (T : Tensor 4 (fun _ => 2)) (k : Fin 4) :
    cutRank T {k} ≤ 2 ^ 1 := by
  unfold cutRank
  have h1 := Matrix.rank_le_card_height (flattening T {k})
  simpa only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, Finset.card_singleton] using h1

lemma c24_cutRank_qubit_pair_le (T : Tensor 4 (fun _ => 2)) {a b : Fin 4} (hab : a ≠ b) :
    cutRank T {a, b} ≤ 2 ^ 2 := by
  unfold cutRank
  have h1 := Matrix.rank_le_card_height (flattening T {a, b})
  simpa only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, Finset.card_pair hab] using h1

lemma c24_localFilterAct_id_clean {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) :
    localFilterAct (fun _ => (1 : Matrix _ _ ℂ)) T = T := by
  funext i
  change ∑ j, (∏ s : Fin n, (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (i s) (j s)) * T j = T i
  have hprod : ∀ j : (s : Fin n) → Fin (dim s),
      (∏ s : Fin n, (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (i s) (j s)) =
        if j = i then 1 else 0 := by
    intro j
    by_cases h : j = i
    · subst h
      simp only [Matrix.one_apply_eq, Finset.prod_const_one, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      obtain ⟨s, hs⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ s) (Matrix.one_apply_ne (Ne.symm hs))
  simp only [hprod, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']

lemma c25_tensorProd_ne_zero {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    {T : Tensor n d₁} {U : Tensor n d₂} (hT : T ≠ 0) (hU : U ≠ 0) :
    tensorProd T U ≠ 0 := by
  have ⟨i, hi⟩ : ∃ i, T i ≠ 0 := Function.ne_iff.mp hT
  have ⟨j, hj⟩ : ∃ j, U j ≠ 0 := Function.ne_iff.mp hU
  intro h0
  have hval := congr_fun h0 (fun s => finProdFinEquiv (i s, j s))
  simp only [tensorProd, Pi.zero_apply, Equiv.symm_apply_apply] at hval
  exact mul_ne_zero hi hj hval

lemma c25_log_div_log2_nat_le {m q : ℕ} (hq : 1 ≤ q) (hm : m ≤ q) :
    Real.log (m : ℝ) / Real.log 2 ≤ Real.log (q : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ (le_of_lt hlog2)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast hq)
  · exact Real.log_le_log (Nat.cast_pos.mpr hm_pos) (Nat.cast_le.mpr hm)

lemma c25_cutRank_diagonal_le {n : ℕ} (q : ℕ) (L : Finset (Fin n)) (hL : L.Nonempty) :
    cutRank (diagonal n q) L ≤ q := by
  rcases hL with ⟨s₀, hs₀⟩
  let A : Matrix ((s : ↥L) → Fin q) (Fin q) ℂ :=
    fun a k => if ∀ s : ↥L, a s = k then 1 else 0
  let B : Matrix (Fin q) ((s : {s : Fin n // s ∉ L}) → Fin q) ℂ :=
    fun k b => if ∀ s : {s : Fin n // s ∉ L}, b s = k then 1 else 0
  have hfac : flattening (diagonal n q) L = A * B := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [flattening, diagonal, A, B]
    rw [Finset.sum_eq_single (a ⟨s₀, hs₀⟩)]
    · let idx : Fin n → Fin q := flattenIdx L a b
      have hidx_L : ∀ s : ↥L, idx s.1 = a s := fun s => by
        simp only [idx, flattenIdx]
        split_ifs with h
        · rfl
        · exact absurd s.2 h
      have hidx_nL : ∀ s : {s : Fin n // s ∉ L}, idx s.1 = b s := fun s => by
        simp only [idx, flattenIdx]
        split_ifs with h
        · exact absurd h s.2
        · rfl
      have hiff : (∀ s t : Fin n, idx s = idx t) ↔
          (∀ s : ↥L, a s = a ⟨s₀, hs₀⟩) ∧ (∀ s : {s : Fin n // s ∉ L}, b s = a ⟨s₀, hs₀⟩) := by
        constructor
        · intro hAll
          refine ⟨fun s => ?_, fun s => ?_⟩
          · rw [← hidx_L s, ← hidx_L ⟨s₀, hs₀⟩]; exact hAll s.1 s₀
          · rw [← hidx_nL s, ← hidx_L ⟨s₀, hs₀⟩]; exact hAll s.1 s₀
        · rintro ⟨ha, hb⟩ s t
          have hval : ∀ u : Fin n, idx u = a ⟨s₀, hs₀⟩ := fun u => by
            by_cases hu : u ∈ L
            · rw [hidx_L ⟨u, hu⟩]; exact ha ⟨u, hu⟩
            · rw [hidx_nL ⟨u, hu⟩]; exact hb ⟨u, hu⟩
          rw [hval s, hval t]
      dsimp only [idx] at hiff
      by_cases ha : ∀ s : ↥L, a s = a ⟨s₀, hs₀⟩ <;>
        by_cases hb : ∀ s : {s : Fin n // s ∉ L}, b s = a ⟨s₀, hs₀⟩
      · simp only [eq_true (hiff.mpr ⟨ha, hb⟩), eq_true ha, eq_true hb, ↓reduceIte, mul_one]
      · simp only [eq_false (fun h => hb (hiff.mp h).2), eq_true ha, eq_false hb, ↓reduceIte, mul_zero]
      · simp only [eq_false (fun h => ha (hiff.mp h).1), eq_false ha, eq_true hb, ↓reduceIte, zero_mul]
      · simp only [eq_false (fun h => ha (hiff.mp h).1), eq_false ha, eq_false hb, ↓reduceIte, zero_mul]
    · intro k _ hk
      have hna : ¬ (∀ s : ↥L, a s = k) := fun h => hk (h ⟨s₀, hs₀⟩).symm
      simp only [hna, ↓reduceIte, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  calc cutRank (diagonal n q) L
      = (A * B).rank := by rw [cutRank, hfac]
    _ ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card (Fin q) := Matrix.rank_le_card_width A
    _ = q := Fintype.card_fin q

lemma c25_cutRankBound_diagonal_le (q : ℕ) (hq : 1 ≤ q) :
    squareCutRankBound (diagonal 4 q) ≤ 2 * (Real.log (q : ℝ) / Real.log 2) := by
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by
    have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have h0 := c25_log_div_log2_nat_le hq (c25_cutRank_diagonal_le (n := 4) q {0} (Finset.singleton_nonempty 0))
  have h1 := c25_log_div_log2_nat_le hq (c25_cutRank_diagonal_le (n := 4) q {1} (Finset.singleton_nonempty 1))
  have h2 := c25_log_div_log2_nat_le hq (c25_cutRank_diagonal_le (n := 4) q {2} (Finset.singleton_nonempty 2))
  have h3 := c25_log_div_log2_nat_le hq (c25_cutRank_diagonal_le (n := 4) q {3} (Finset.singleton_nonempty 3))
  have h01 := c25_log_div_log2_nat_le hq (c25_cutRank_diagonal_le (n := 4) q {0, 1} ⟨0, by simp⟩)
  have h12 := c25_log_div_log2_nat_le hq (c25_cutRank_diagonal_le (n := 4) q {1, 2} ⟨1, by simp⟩)
  unfold squareCutRankBound
  have hs1 : (1 - Real.sqrt 2 / 2) *
      (Real.log (cutRank (diagonal 4 q) {0} : ℝ) / Real.log 2 +
       Real.log (cutRank (diagonal 4 q) {1} : ℝ) / Real.log 2 +
       Real.log (cutRank (diagonal 4 q) {2} : ℝ) / Real.log 2 +
       Real.log (cutRank (diagonal 4 q) {3} : ℝ) / Real.log 2) ≤
      (1 - Real.sqrt 2 / 2) * (4 * (Real.log (q : ℝ) / Real.log 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hw1
  have hs2 : (Real.sqrt 2 - 1) *
      (Real.log (cutRank (diagonal 4 q) {0, 1} : ℝ) / Real.log 2 +
       Real.log (cutRank (diagonal 4 q) {1, 2} : ℝ) / Real.log 2) ≤
      (Real.sqrt 2 - 1) * (2 * (Real.log (q : ℝ) / Real.log 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hw2
  linarith

theorem c25_qte_reg_diagonal_rank_tight (q : ℕ) (hq : 1 ≤ q) :
    squareCutRankBound (diagonal 4 q) ≤ qte_regSquareCroftonPrice (diagonal 4 q) := by
  rw [qte_reg_diagonal q hq]
  have h := c25_cutRankBound_diagonal_le q hq
  linarith [mul_div_assoc (2 : ℝ) (Real.log (q : ℝ)) (Real.log 2)]

lemma c25_diagonal_ne_zero (q : ℕ) (hq : 1 ≤ q) : diagonal 4 q ≠ 0 := by
  intro h0
  have hval := congr_fun h0 (fun _ => ⟨0, hq⟩)
  simp only [diagonal, Pi.zero_apply, forall_const, ↓reduceIte] at hval
  exact one_ne_zero hval

theorem c25_qte_reg_add_diagonal_right {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (hT : T ≠ 0)
    (hT_tight : squareCutRankBound T ≤ qte_regSquareCroftonPrice T)
    (q : ℕ) (hq : 1 ≤ q) :
    qte_regSquareCroftonPrice (tensorProd T (diagonal 4 q)) =
      qte_regSquareCroftonPrice T + qte_regSquareCroftonPrice (diagonal 4 q) :=
  c24_qte_reg_add_of_rank_tight T (diagonal 4 q) hT (c25_diagonal_ne_zero q hq)
    hT_tight (c25_qte_reg_diagonal_rank_tight q hq)

lemma c26_check_cutRankBound {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    squareCutRankBound T =
      (1 - Real.sqrt 2 / 2) *
        (Real.log (cutRank T {0} : ℝ) / Real.log 2 +
         Real.log (cutRank T {1} : ℝ) / Real.log 2 +
         Real.log (cutRank T {2} : ℝ) / Real.log 2 +
         Real.log (cutRank T {3} : ℝ) / Real.log 2) +
      (Real.sqrt 2 - 1) *
        (Real.log (cutRank T {0, 1} : ℝ) / Real.log 2 +
         Real.log (cutRank T {1, 2} : ℝ) / Real.log 2) := by
  unfold squareCutRankBound
  ring

lemma c26_w1_pos : 0 < w1 := by
  unfold w1
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

lemma c26_w2_pos : 0 < w2 := by
  unfold w2
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

lemma c26_w_sum_two : 4 * w1 + 2 * w2 = 2 := by
  unfold w1 w2
  ring

lemma c26_ghz4_benchmark :
    squareCroftonSup (diagonal 4 2) = 2 ∧
    qte_regSquareCroftonPrice (diagonal 4 2) = 2 := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h1 := c5_target_3_established_core.1 2 (by norm_num)
  have h2 := qte_reg_diagonal 2 (by norm_num)
  push_cast at h1 h2
  exact ⟨by rw [h1]; field_simp [hlog2], by rw [h2]; field_simp [hlog2]⟩

lemma c26_cluster4_ne_zero : Cluster4 ≠ 0 := by
  intro h
  have h0 := congr_fun h (fun _ => 0)
  simp [Cluster4] at h0

lemma c26_cluster4_normSq : tensorNormSq Cluster4 = 16 := by
  unfold tensorNormSq Cluster4
  have h1 : ∀ idx : Fin 4 → Fin 2,
      ‖(-1 : ℂ) ^ ((idx 0).val * (idx 1).val + (idx 1).val * (idx 2).val +
        (idx 2).val * (idx 3).val + (idx 3).val * (idx 0).val)‖ ^ 2 = 1 := by
    intro idx
    rw [norm_pow, norm_neg, norm_one, one_pow, one_pow]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  norm_num

lemma c26_ame43_ne_zero : AME43 ≠ 0 := by
  intro h
  have h0 := congr_fun h (fun _ => 0)
  simp [AME43] at h0

lemma c26_w4_ne_zero : W4 ≠ 0 := by
  intro h
  have h0 := congr_fun h (fun s => if s = 0 then 1 else 0)
  simp [W4] at h0

lemma c26_bmix_ne_zero : Bmix ≠ 0 := by
  intro h
  have h1 := qte_bmix_two_copy_lower
  have h0 : tensorProd Bmix Bmix = 0 := by
    ext idx
    simp [tensorProd, h]
  have hzero : squareCroftonSup (tensorProd Bmix Bmix) ≤ 0 := by
    rw [h0]
    apply c2_squareCroftonPrice_le_of_forall
    intro C _
    have hC0 : localFilterAct C (0 : Tensor 4 _) = 0 := by
      ext idx; simp [localFilterAct]
    rw [hC0]
    simp [squareCroftonEntropy, c24_cutEntropy_zero]
  linarith

lemma c26_ame43_cutRankBound_le :
    squareCutRankBound AME43 ≤ 2 * Real.sqrt 2 * (Real.log 3 / Real.log 2) := by
  have hcard1 : ∀ k : Fin 4,
      Fintype.card ((s : {s : Fin 4 // s ∈ ({k} : Finset (Fin 4))}) → Fin 3) = 3 := by
    intro k
    rw [Fintype.card_fun, Fintype.card_coe, Finset.card_singleton, Fintype.card_fin]
    norm_num
  have hcard2 : ∀ (a b : Fin 4), a ≠ b →
      Fintype.card ((s : {s : Fin 4 // s ∈ ({a, b} : Finset (Fin 4))}) → Fin 3) = 9 := by
    intro a b hab
    rw [Fintype.card_fun, Fintype.card_coe, Finset.card_pair hab, Fintype.card_fin]
    norm_num
  have hr1 : ∀ k : Fin 4, Real.log (cutRank AME43 {k} : ℝ) / Real.log 2 ≤
      Real.log 3 / Real.log 2 := by
    intro k
    have hle : cutRank AME43 {k} ≤ 3 := by
      simpa only [hcard1 k] using c23_cutRank_le_card_left AME43 {k}
    simpa using c25_log_div_log2_nat_le (by norm_num : 1 ≤ 3) hle
  have hlog9 : Real.log (9 : ℝ) / Real.log 2 = 2 * (Real.log 3 / Real.log 2) := by
    have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h9, Real.log_pow]; ring
  have hr2 : ∀ (a b : Fin 4), a ≠ b →
      Real.log (cutRank AME43 {a, b} : ℝ) / Real.log 2 ≤
      2 * (Real.log 3 / Real.log 2) := by
    intro a b hab
    have hle : cutRank AME43 {a, b} ≤ 9 := by
      simpa only [hcard2 a b hab] using c23_cutRank_le_card_left AME43 {a, b}
    rw [← hlog9]
    simpa using c25_log_div_log2_nat_le (by norm_num : 1 ≤ 9) hle
  have h0 := hr1 0
  have h1 := hr1 1
  have h2 := hr1 2
  have h3 := hr1 3
  have h01 := hr2 0 1 (by decide)
  have h12 := hr2 1 2 (by decide)
  have hw1 : 0 ≤ (1 : ℝ) - Real.sqrt 2 / 2 := le_of_lt c26_w1_pos
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := le_of_lt c26_w2_pos
  rw [c26_check_cutRankBound]
  nlinarith

lemma c26_cluster4_cutRankBound_le :
    squareCutRankBound Cluster4 ≤ 2 * Real.sqrt 2 := by
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hr1 : ∀ k : Fin 4, Real.log (cutRank Cluster4 {k} : ℝ) / Real.log 2 ≤ 1 := by
    intro k
    have hle : cutRank Cluster4 {k} ≤ 2 := by
      simpa using c24_cutRank_qubit_singleton_le Cluster4 k
    have h := c25_log_div_log2_nat_le (by norm_num : 1 ≤ 2) hle
    have h2 : Real.log ((2 : ℕ) : ℝ) / Real.log 2 = 1 := by
      push_cast; exact div_self hlog2_ne
    linarith
  have hr2 : ∀ (a b : Fin 4), a ≠ b →
      Real.log (cutRank Cluster4 {a, b} : ℝ) / Real.log 2 ≤ 2 := by
    intro a b hab
    have hle : cutRank Cluster4 {a, b} ≤ 4 := by
      simpa using c24_cutRank_qubit_pair_le Cluster4 hab
    have h := c25_log_div_log2_nat_le (by norm_num : 1 ≤ 4) hle
    have h4 : Real.log ((4 : ℕ) : ℝ) / Real.log 2 = 2 := by
      have h4' : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4', Real.log_pow]
      push_cast
      field_simp [hlog2_ne]
    linarith
  have h0 := hr1 0
  have h1 := hr1 1
  have h2 := hr1 2
  have h3 := hr1 3
  have h01 := hr2 0 1 (by decide)
  have h12 := hr2 1 2 (by decide)
  have hw1 : 0 ≤ (1 : ℝ) - Real.sqrt 2 / 2 := le_of_lt c26_w1_pos
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := le_of_lt c26_w2_pos
  rw [c26_check_cutRankBound]
  nlinarith

lemma c26_cluster4_reg_le :
    qte_regSquareCroftonPrice Cluster4 ≤ 2 * Real.sqrt 2 :=
  le_trans (c24_qte_reg_le_cutRankBound Cluster4 c26_cluster4_ne_zero)
    c26_cluster4_cutRankBound_le

lemma c26_ame43_reg_le :
    qte_regSquareCroftonPrice AME43 ≤ 2 * Real.sqrt 2 * (Real.log 3 / Real.log 2) :=
  le_trans (c24_qte_reg_le_cutRankBound AME43 c26_ame43_ne_zero)
    c26_ame43_cutRankBound_le

lemma c26_ame43_normSq : tensorNormSq AME43 = 9 := by
  unfold tensorNormSq AME43
  have h : ∀ idx : Fin 4 → Fin 3,
      ‖(if idx 2 = idx 0 + idx 1 ∧ idx 3 = idx 0 + idx 1 + idx 1 then (1 : ℂ) else 0)‖ ^ 2 =
      if idx 2 = idx 0 + idx 1 ∧ idx 3 = idx 0 + idx 1 + idx 1 then (1 : ℝ) else 0 := by
    intro idx
    split_ifs <;> norm_num
  simp only [h, Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun idx : Fin 4 → Fin 3 =>
      idx 2 = idx 0 + idx 1 ∧ idx 3 = idx 0 + idx 1 + idx 1)).card = 9 := by
    have hbij : (Finset.univ.filter (fun idx : Fin 4 → Fin 3 =>
        idx 2 = idx 0 + idx 1 ∧ idx 3 = idx 0 + idx 1 + idx 1)).card =
        (Finset.univ : Finset (Fin 3 × Fin 3)).card := by
      refine Finset.card_bij (fun idx _ => (idx 0, idx 1)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro idx₁ h₁ idx₂ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have h0 : idx₁ 0 = idx₂ 0 := congrArg Prod.fst heq
        have h1 : idx₁ 1 = idx₂ 1 := congrArg Prod.snd heq
        funext s
        fin_cases s
        · exact h0
        · exact h1
        · change idx₁ 2 = idx₂ 2; rw [h₁.1, h₂.1, h0, h1]
        · change idx₁ 3 = idx₂ 3; rw [h₁.2, h₂.2, h0, h1]
      · intro p _
        refine ⟨fun s => match s with | 0 => p.1 | 1 => p.2 | 2 => p.1 + p.2 | 3 => p.1 + p.2 + p.2,
          ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hcard]
  norm_num

lemma c26_w4_upper_tri_support
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hB : ∀ s : Fin 4, B s 1 0 = 0)
    (idx : Fin 4 → Fin 2)
    (hidx : 2 ≤ (idx 0).val + (idx 1).val + (idx 2).val + (idx 3).val) :
    localFilterAct B W4 idx = 0 := by
  unfold localFilterAct W4
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with hj
  · have hex : ∃ s : Fin 4, idx s = 1 ∧ j s = 0 := by
      by_contra hall
      push Not at hall
      have hle : ∀ s : Fin 4, (idx s).val ≤ (j s).val := by
        intro s
        have hlt := (idx s).isLt
        have hjlt := (j s).isLt
        by_cases hi : idx s = 1
        · have hjne : j s ≠ 0 := hall s hi
          have : (j s).val ≠ 0 := fun h0 => hjne (Fin.ext h0)
          omega
        · have : (idx s).val ≠ 1 := fun h1 => hi (Fin.ext h1)
          omega
      have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
      omega
    rcases hex with ⟨s, his, hjs⟩
    have hprod : (∏ t : Fin 4, B t (idx t) (j t)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (by rw [his, hjs, hB s])
    simp [hprod]
  · simp

lemma c26_cluster4_pair01_sum (a0 a1 b0 b1 : Fin 2) :
    ∑ c2 : Fin 2, ∑ c3 : Fin 2,
      ((-1 : ℂ) ^ (a0.val * a1.val + a1.val * c2.val + c2.val * c3.val + c3.val * a0.val)) *
      starRingEnd ℂ ((-1 : ℂ) ^ (b0.val * b1.val + b1.val * c2.val + c2.val * c3.val + c3.val * b0.val)) =
      if a0 = b0 ∧ a1 = b1 then (4 : ℂ) else 0 := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [Fin.sum_univ_two] <;> norm_num

lemma c26_cluster4_pair12_sum (a1 a2 b1 b2 : Fin 2) :
    ∑ c0 : Fin 2, ∑ c3 : Fin 2,
      ((-1 : ℂ) ^ (c0.val * a1.val + a1.val * a2.val + a2.val * c3.val + c3.val * c0.val)) *
      starRingEnd ℂ ((-1 : ℂ) ^ (c0.val * b1.val + b1.val * b2.val + b2.val * c3.val + c3.val * c0.val)) =
      if a1 = b1 ∧ a2 = b2 then (4 : ℂ) else 0 := by
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [Fin.sum_univ_two] <;> norm_num

lemma c27_sqEnt_eq {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    squareCroftonEntropy T =
      w1 * (cutEntropy T {0} + cutEntropy T {1} + cutEntropy T {2} + cutEntropy T {3}) +
      w2 * (cutEntropy T ({0, 1} : Finset (Fin 4)) + cutEntropy T ({1, 2} : Finset (Fin 4))) := by
  unfold squareCroftonEntropy w1 w2
  ring

lemma c27_crb_eq {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    squareCutRankBound T =
      w1 * (Real.log (cutRank T {0} : ℝ) / Real.log 2 +
                Real.log (cutRank T {1} : ℝ) / Real.log 2 +
                Real.log (cutRank T {2} : ℝ) / Real.log 2 +
                Real.log (cutRank T {3} : ℝ) / Real.log 2) +
      w2 * (Real.log (cutRank T ({0, 1} : Finset (Fin 4)) : ℝ) / Real.log 2 +
                Real.log (cutRank T ({1, 2} : Finset (Fin 4)) : ℝ) / Real.log 2) := by
  unfold squareCutRankBound w1 w2
  ring

lemma c27_bmix_benchmark :
    squareCroftonSup Bmix ≤ (221 : ℝ) / 100 ∧
      (222 : ℝ) / 100 < qte_regSquareCroftonPrice Bmix := by
  refine ⟨qte_bmix_single_copy_upper, ?_⟩
  have hne : tensorProd Bmix Bmix ≠ 0 :=
    c25_tensorProd_ne_zero c26_bmix_ne_zero c26_bmix_ne_zero
  have hpow2 : tensorPow4 Bmix 2 =
      tensorProd (qte_reindexTensor (fun _ => qte_oneMulEquiv 2) Bmix)
        (qte_reindexTensor (fun _ => Equiv.refl (Fin 2)) Bmix) := by
    rw [qte_reindexTensor_refl, ← qte_tensorProd_diagonal_one_left]
    rfl
  rw [qte_reindexTensor_tensorProd] at hpow2
  have hprice : squareCroftonSup (tensorPow4 Bmix 2) =
      squareCroftonSup (tensorProd Bmix Bmix) := by
    rw [hpow2]
    exact qte_squareCroftonPrice_reindex_of_eq (by funext _; rfl) _ hne
  have hle : squareCroftonSup (tensorPow4 Bmix 2) ≤
      qte_regSquareCroftonPrice (tensorPow4 Bmix 2) :=
    qte_squareCroftonPrice_le_reg (qte_tensorPow_ne_zero c26_bmix_ne_zero 2)
  rw [qte_reg_pow c26_bmix_ne_zero 2 (by norm_num)] at hle
  have hlow := qte_bmix_two_copy_lower
  norm_num at hle
  linarith

def c27_compl01_equiv (q : ℕ) :
    Fin q × Fin q ≃ ({s : Fin 4 // s ∉ ({0, 1} : Finset (Fin 4))} → Fin q) where
  toFun p s := if s.1 = 2 then p.1 else p.2
  invFun c := (c ⟨2, by decide⟩, c ⟨3, by decide⟩)
  left_inv p := by ext <;> rfl
  right_inv c := by
    funext ⟨s, hs⟩
    fin_cases s
    · exfalso; exact hs (by decide)
    · exfalso; exact hs (by decide)
    · rfl
    · rfl

def c27_compl12_equiv (q : ℕ) :
    Fin q × Fin q ≃ ({s : Fin 4 // s ∉ ({1, 2} : Finset (Fin 4))} → Fin q) where
  toFun p s := if s.1 = 0 then p.1 else p.2
  invFun c := (c ⟨0, by decide⟩, c ⟨3, by decide⟩)
  left_inv p := by ext <;> rfl
  right_inv c := by
    funext ⟨s, hs⟩
    fin_cases s
    · rfl
    · exfalso; exact hs (by decide)
    · exfalso; exact hs (by decide)
    · rfl

def c27_complSing_equiv (q : ℕ) (k : Fin 4) :
    Fin q × Fin q × Fin q ≃ ({s : Fin 4 // s ∉ ({k} : Finset (Fin 4))} → Fin q) :=
  match k with
  | ⟨0, _⟩ =>
    { toFun := fun p s => if s.1 = 1 then p.1 else if s.1 = 2 then p.2.1 else p.2.2
      invFun := fun c => (c ⟨1, by simp⟩, c ⟨2, by simp [Fin.ext_iff]⟩, c ⟨3, by simp [Fin.ext_iff]⟩)
      left_inv := fun _ => rfl
      right_inv := fun c => by
        funext ⟨s, hs⟩
        fin_cases s
        · exfalso; exact hs (by simp)
        · rfl
        · rfl
        · rfl }
  | ⟨1, _⟩ =>
    { toFun := fun p s => if s.1 = 0 then p.1 else if s.1 = 2 then p.2.1 else p.2.2
      invFun := fun c => (c ⟨0, by simp⟩, c ⟨2, by simp [Fin.ext_iff]⟩, c ⟨3, by simp [Fin.ext_iff]⟩)
      left_inv := fun _ => rfl
      right_inv := fun c => by
        funext ⟨s, hs⟩
        fin_cases s
        · rfl
        · exfalso; exact hs (by simp)
        · rfl
        · rfl }
  | ⟨2, _⟩ =>
    { toFun := fun p s => if s.1 = 0 then p.1 else if s.1 = 1 then p.2.1 else p.2.2
      invFun := fun c => (c ⟨0, by simp [Fin.ext_iff]⟩, c ⟨1, by simp [Fin.ext_iff]⟩, c ⟨3, by simp [Fin.ext_iff]⟩)
      left_inv := fun _ => rfl
      right_inv := fun c => by
        funext ⟨s, hs⟩
        fin_cases s
        · rfl
        · rfl
        · exfalso; exact hs (by simp)
        · rfl }
  | ⟨3, _⟩ =>
    { toFun := fun p s => if s.1 = 0 then p.1 else if s.1 = 1 then p.2.1 else p.2.2
      invFun := fun c => (c ⟨0, by simp [Fin.ext_iff]⟩, c ⟨1, by simp [Fin.ext_iff]⟩, c ⟨2, by simp [Fin.ext_iff]⟩)
      left_inv := fun _ => rfl
      right_inv := fun c => by
        funext ⟨s, hs⟩
        fin_cases s
        · rfl
        · rfl
        · rfl
        · exfalso; exact hs (by simp) }

lemma c27_cluster4_rdm_01 :
    reducedDensityMatrix Cluster4 ({0, 1} : Finset (Fin 4)) =
      ((Fintype.card ((s : {s : Fin 4 // s ∈ ({0, 1} : Finset (Fin 4))}) → Fin 2) : ℂ)⁻¹) • 1 := by
  have hcard : Fintype.card ((s : {s : Fin 4 // s ∈ ({0, 1} : Finset (Fin 4))}) → Fin 2) = 4 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; decide
  rw [hcard]
  ext a b
  rw [c14_rdm_eq_unnorm_div, c26_cluster4_normSq]
  have hun : c14_unnormRDM Cluster4 ({0, 1} : Finset (Fin 4)) a b =
      if a = b then (4 : ℂ) else 0 := by
    change ∑ c, Cluster4 (combineIdx ({0, 1} : Finset (Fin 4)) a c) *
        starRingEnd ℂ (Cluster4 (combineIdx ({0, 1} : Finset (Fin 4)) b c)) = _
    rw [← Fintype.sum_equiv (c27_compl01_equiv 2) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hsum := c26_cluster4_pair01_sum (a ⟨0, by decide⟩) (a ⟨1, by decide⟩)
      (b ⟨0, by decide⟩) (b ⟨1, by decide⟩)
    have heq : (a ⟨0, by decide⟩ = b ⟨0, by decide⟩ ∧ a ⟨1, by decide⟩ = b ⟨1, by decide⟩) ↔ a = b := by
      constructor
      · rintro ⟨h0, h1⟩; funext ⟨s, hs⟩; fin_cases s
        · exact h0
        · exact h1
        · simp at hs
        · simp at hs
      · rintro rfl; exact ⟨rfl, rfl⟩
    rw [if_congr heq rfl rfl] at hsum
    simpa [Cluster4, combineIdx, c27_compl01_equiv] using hsum
  rw [hun]
  by_cases hab : a = b
  · simp [hab]; norm_num
  · simp [hab]

lemma c27_cluster4_rdm_12 :
    reducedDensityMatrix Cluster4 ({1, 2} : Finset (Fin 4)) =
      ((Fintype.card ((s : {s : Fin 4 // s ∈ ({1, 2} : Finset (Fin 4))}) → Fin 2) : ℂ)⁻¹) • 1 := by
  have hcard : Fintype.card ((s : {s : Fin 4 // s ∈ ({1, 2} : Finset (Fin 4))}) → Fin 2) = 4 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; decide
  rw [hcard]
  ext a b
  rw [c14_rdm_eq_unnorm_div, c26_cluster4_normSq]
  have hun : c14_unnormRDM Cluster4 ({1, 2} : Finset (Fin 4)) a b =
      if a = b then (4 : ℂ) else 0 := by
    change ∑ c, Cluster4 (combineIdx ({1, 2} : Finset (Fin 4)) a c) *
        starRingEnd ℂ (Cluster4 (combineIdx ({1, 2} : Finset (Fin 4)) b c)) = _
    rw [← Fintype.sum_equiv (c27_compl12_equiv 2) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hsum := c26_cluster4_pair12_sum (a ⟨1, by decide⟩) (a ⟨2, by decide⟩)
      (b ⟨1, by decide⟩) (b ⟨2, by decide⟩)
    have heq : (a ⟨1, by decide⟩ = b ⟨1, by decide⟩ ∧ a ⟨2, by decide⟩ = b ⟨2, by decide⟩) ↔ a = b := by
      constructor
      · rintro ⟨h1, h2⟩; funext ⟨s, hs⟩; fin_cases s
        · simp at hs
        · exact h1
        · exact h2
        · simp at hs
      · rintro rfl; exact ⟨rfl, rfl⟩
    rw [if_congr heq rfl rfl] at hsum
    simpa [Cluster4, combineIdx, c27_compl12_equiv] using hsum
  rw [hun]
  by_cases hab : a = b
  · simp [hab]; norm_num
  · simp [hab]

lemma c27_cluster4_rdm_singleton (k : Fin 4) :
    reducedDensityMatrix Cluster4 ({k} : Finset (Fin 4)) =
      ((Fintype.card ((s : {s : Fin 4 // s ∈ ({k} : Finset (Fin 4))}) → Fin 2) : ℂ)⁻¹) • 1 := by
  have hcard : Fintype.card ((s : {s : Fin 4 // s ∈ ({k} : Finset (Fin 4))}) → Fin 2) = 2 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_singleton, pow_one]
  rw [hcard]
  ext a b
  rw [c14_rdm_eq_unnorm_div, c26_cluster4_normSq]
  have hun : c14_unnormRDM Cluster4 ({k} : Finset (Fin 4)) a b =
      if a = b then (8 : ℂ) else 0 := by
    change ∑ c, Cluster4 (combineIdx ({k} : Finset (Fin 4)) a c) *
        starRingEnd ℂ (Cluster4 (combineIdx ({k} : Finset (Fin 4)) b c)) = _
    rw [← Fintype.sum_equiv (c27_complSing_equiv 2 k) _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    have heq : a ⟨k, Finset.mem_singleton_self k⟩ = b ⟨k, Finset.mem_singleton_self k⟩ ↔ a = b := by
      constructor
      · intro h; funext ⟨s, hs⟩
        have hsk : s = k := Finset.mem_singleton.mp hs
        subst hsk; exact h
      · rintro rfl; rfl
    rw [← if_congr heq rfl rfl]
    fin_cases k <;> dsimp only at *
    · obtain ⟨x, hx⟩ : ∃ x : Fin 2, a ⟨0, Finset.mem_singleton_self 0⟩ = x := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : Fin 2, b ⟨0, Finset.mem_singleton_self 0⟩ = y := ⟨_, rfl⟩
      fin_cases x <;> fin_cases y <;> dsimp only at hx hy <;>
        simp [Cluster4, combineIdx, c27_complSing_equiv, hx, hy] <;> norm_num
    · obtain ⟨x, hx⟩ : ∃ x : Fin 2, a ⟨1, Finset.mem_singleton_self 1⟩ = x := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : Fin 2, b ⟨1, Finset.mem_singleton_self 1⟩ = y := ⟨_, rfl⟩
      fin_cases x <;> fin_cases y <;> dsimp only at hx hy <;>
        simp [Cluster4, combineIdx, c27_complSing_equiv, hx, hy] <;> norm_num
    · obtain ⟨x, hx⟩ : ∃ x : Fin 2, a ⟨2, Finset.mem_singleton_self 2⟩ = x := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : Fin 2, b ⟨2, Finset.mem_singleton_self 2⟩ = y := ⟨_, rfl⟩
      fin_cases x <;> fin_cases y <;> dsimp only at hx hy <;>
        simp [Cluster4, combineIdx, c27_complSing_equiv, hx, hy] <;> norm_num
    · obtain ⟨x, hx⟩ : ∃ x : Fin 2, a ⟨3, Finset.mem_singleton_self 3⟩ = x := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : Fin 2, b ⟨3, Finset.mem_singleton_self 3⟩ = y := ⟨_, rfl⟩
      fin_cases x <;> fin_cases y <;> dsimp only at hx hy <;>
        simp [Cluster4, combineIdx, c27_complSing_equiv, hx, hy] <;> norm_num
  rw [hun]
  by_cases hab : a = b
  · simp [hab]; norm_num
  · simp [hab]

lemma c27_ame43_rdm_01 :
    reducedDensityMatrix AME43 ({0, 1} : Finset (Fin 4)) =
      ((Fintype.card ((s : {s : Fin 4 // s ∈ ({0, 1} : Finset (Fin 4))}) → Fin 3) : ℂ)⁻¹) • 1 := by
  have hcard : Fintype.card ((s : {s : Fin 4 // s ∈ ({0, 1} : Finset (Fin 4))}) → Fin 3) = 9 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; decide
  rw [hcard]
  ext a b
  rw [c14_rdm_eq_unnorm_div, c26_ame43_normSq]
  have hun : c14_unnormRDM AME43 ({0, 1} : Finset (Fin 4)) a b =
      if a = b then (1 : ℂ) else 0 := by
    change ∑ c, AME43 (combineIdx ({0, 1} : Finset (Fin 4)) a c) *
        starRingEnd ℂ (AME43 (combineIdx ({0, 1} : Finset (Fin 4)) b c)) = _
    rw [← Fintype.sum_equiv (c27_compl01_equiv 3) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    set a0 := a ⟨0, by decide⟩
    set a1 := a ⟨1, by decide⟩
    set b0 := b ⟨0, by decide⟩
    set b1 := b ⟨1, by decide⟩
    rw [Fintype.sum_eq_single (a0 + a1)]
    · rw [Fintype.sum_eq_single (a0 + a1 + a1)]
      · have heq : (a0 = b0 ∧ a1 = b1) ↔ a = b := by
          constructor
          · rintro ⟨h0, h1⟩; funext ⟨s, hs⟩; fin_cases s
            · exact h0
            · exact h1
            · simp at hs
            · simp at hs
          · rintro rfl; exact ⟨rfl, rfl⟩
        have hlin : (a0 + a1 = b0 + b1 ∧ a0 + a1 + a1 = b0 + b1 + b1) ↔ (a0 = b0 ∧ a1 = b1) := by
          constructor
          · rintro ⟨h1, h2⟩
            have hb1 : a1 = b1 := by rw [h1] at h2; exact add_left_cancel h2
            rw [hb1] at h1
            exact ⟨add_right_cancel h1, hb1⟩
          · rintro ⟨h0, h1⟩; rw [h0, h1]; exact ⟨rfl, rfl⟩
        rw [← if_congr (hlin.trans heq) rfl rfl]
        simp [AME43, combineIdx, c27_compl01_equiv, a0, a1, b0, b1, apply_ite]
      · intro x3 hx3
        have hx3' : x3 ≠ a ⟨0, by decide⟩ + a ⟨1, by decide⟩ + a ⟨1, by decide⟩ := hx3
        simp [AME43, combineIdx, c27_compl01_equiv, hx3']
    · intro x2 hx2
      apply Finset.sum_eq_zero
      intro x3 _
      have hx2' : x2 ≠ a ⟨0, by decide⟩ + a ⟨1, by decide⟩ := hx2
      simp [AME43, combineIdx, c27_compl01_equiv, hx2']
  rw [hun]
  by_cases hab : a = b <;> simp [hab]

lemma c27_ame43_rdm_12 :
    reducedDensityMatrix AME43 ({1, 2} : Finset (Fin 4)) =
      ((Fintype.card ((s : {s : Fin 4 // s ∈ ({1, 2} : Finset (Fin 4))}) → Fin 3) : ℂ)⁻¹) • 1 := by
  have hcard : Fintype.card ((s : {s : Fin 4 // s ∈ ({1, 2} : Finset (Fin 4))}) → Fin 3) = 9 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; decide
  rw [hcard]
  ext a b
  rw [c14_rdm_eq_unnorm_div, c26_ame43_normSq]
  have hun : c14_unnormRDM AME43 ({1, 2} : Finset (Fin 4)) a b =
      if a = b then (1 : ℂ) else 0 := by
    change ∑ c, AME43 (combineIdx ({1, 2} : Finset (Fin 4)) a c) *
        starRingEnd ℂ (AME43 (combineIdx ({1, 2} : Finset (Fin 4)) b c)) = _
    rw [← Fintype.sum_equiv (c27_compl12_equiv 3) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have h1m : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
    have h2m : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
    have hcomb : ∀ (f : {s : Fin 4 // s ∈ ({1, 2} : Finset (Fin 4))} → Fin 3) (x0 x3 : Fin 3),
        AME43 (combineIdx ({1, 2} : Finset (Fin 4)) f (c27_compl12_equiv 3 (x0, x3))) =
          if f ⟨2, h2m⟩ = x0 + f ⟨1, h1m⟩ ∧ x3 = x0 + f ⟨1, h1m⟩ + f ⟨1, h1m⟩ then 1 else 0 := by
      intro f x0 x3; simp [AME43, combineIdx, c27_compl12_equiv]
    simp_rw [hcomb]
    set a1 := a ⟨1, h1m⟩
    set a2 := a ⟨2, h2m⟩
    set b1 := b ⟨1, h1m⟩
    set b2 := b ⟨2, h2m⟩
    rw [Fintype.sum_eq_single (a2 - a1)]
    · rw [Fintype.sum_eq_single (a2 + a1)]
      · have heq : (a1 = b1 ∧ a2 = b2) ↔ a = b := by
          constructor
          · rintro ⟨h1, h2⟩; funext ⟨s, hs⟩; fin_cases s
            · simp at hs
            · exact h1
            · exact h2
            · simp at hs
          · rintro rfl; exact ⟨rfl, rfl⟩
        have hlin : (b2 = a2 - a1 + b1 ∧ a2 + a1 = a2 - a1 + b1 + b1) ↔ (a1 = b1 ∧ a2 = b2) :=
          (by decide : ∀ u v w z : Fin 3,
            (z = v - u + w ∧ v + u = v - u + w + w) ↔ (u = w ∧ v = z)) a1 a2 b1 b2
        have ha_ok : a2 = a2 - a1 + a1 ∧ a2 + a1 = a2 - a1 + a1 + a1 :=
          (by decide : ∀ u v : Fin 3, v = v - u + u ∧ v + u = v - u + u + u) a1 a2
        rw [ite_eq_left ha_ok, one_mul, if_congr (hlin.trans heq) rfl rfl]
        by_cases hab : a = b <;> simp [hab]
      · intro x3 hx3
        have hne3 : ¬ (a2 = a2 - a1 + a1 ∧ x3 = a2 - a1 + a1 + a1) := fun h =>
          hx3 ((by decide : ∀ u v x : Fin 3, x = v - u + u + u → x = v + u) a1 a2 x3 h.2)
        rw [ite_eq_right hne3, zero_mul]
    · intro x0 hx0
      apply Finset.sum_eq_zero
      intro x3 _
      have hne0 : ¬ (a2 = x0 + a1 ∧ x3 = x0 + a1 + a1) := fun h =>
        hx0 ((by decide : ∀ u v x : Fin 3, v = x + u → x = v - u) a1 a2 x0 h.1)
      rw [ite_eq_right hne0, zero_mul]
  rw [hun]
  by_cases hab : a = b <;> simp [hab]

lemma c27_sum_triple_eq (P : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Prop)
    [∀ x u v w, Decidable (P x u v w)]
    (v₀ w₀ : Fin 3 → Fin 3 → Fin 3)
    (huniq : ∀ x u v w, P x u v w ↔ v = v₀ x u ∧ w = w₀ x u)
    (hinj : ∀ x y u, P y u (v₀ x u) (w₀ x u) ↔ x = y)
    (x y : Fin 3) :
    (∑ p : Fin 3 × Fin 3 × Fin 3,
      (if P x p.1 p.2.1 p.2.2 then (1 : ℂ) else 0) *
      starRingEnd ℂ (if P y p.1 p.2.1 p.2.2 then (1 : ℂ) else 0)) =
    if x = y then 3 else 0 := by
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ u : Fin 3,
      (∑ v : Fin 3, ∑ w : Fin 3,
        (if P x u v w then (1 : ℂ) else 0) *
        starRingEnd ℂ (if P y u v w then (1 : ℂ) else 0)) =
      if x = y then 1 else 0 := by
    intro u
    rw [Fintype.sum_eq_single (v₀ x u)]
    · rw [Fintype.sum_eq_single (w₀ x u)]
      · rw [ite_eq_left ((huniq x u _ _).mpr ⟨rfl, rfl⟩), one_mul,
          if_congr (hinj x y u) rfl rfl]
        by_cases hxy : x = y <;> simp [hxy]
      · intro w hw
        rw [ite_eq_right (fun h => hw ((huniq x u _ _).mp h).2), zero_mul]
    · intro v hv
      apply Finset.sum_eq_zero; intro w _
      rw [ite_eq_right (fun h => hv ((huniq x u _ _).mp h).1), zero_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  by_cases hxy : x = y
  · simp only [hxy, ↓reduceIte, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  · simp only [hxy, ↓reduceIte, smul_zero]

lemma c27_ame43_rdm_singleton (k : Fin 4) :
    reducedDensityMatrix AME43 ({k} : Finset (Fin 4)) =
      ((Fintype.card ((s : {s : Fin 4 // s ∈ ({k} : Finset (Fin 4))}) → Fin 3) : ℂ)⁻¹) • 1 := by
  have hcard : Fintype.card ((s : {s : Fin 4 // s ∈ ({k} : Finset (Fin 4))}) → Fin 3) = 3 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_singleton, pow_one]
  rw [hcard]
  ext a b
  rw [c14_rdm_eq_unnorm_div, c26_ame43_normSq]
  have hun : c14_unnormRDM AME43 ({k} : Finset (Fin 4)) a b =
      if a = b then (3 : ℂ) else 0 := by
    change ∑ c, AME43 (combineIdx ({k} : Finset (Fin 4)) a c) *
        starRingEnd ℂ (AME43 (combineIdx ({k} : Finset (Fin 4)) b c)) = _
    rw [← Fintype.sum_equiv (c27_complSing_equiv 3 k) _ _ (fun _ => rfl)]
    have heq : a ⟨k, Finset.mem_singleton_self k⟩ = b ⟨k, Finset.mem_singleton_self k⟩ ↔ a = b := by
      constructor
      · intro h; funext ⟨s, hs⟩
        have hsk : s = k := Finset.mem_singleton.mp hs
        subst hsk; exact h
      · rintro rfl; rfl
    rw [← if_congr heq rfl rfl]
    fin_cases k <;> dsimp only at *
    · refine (Finset.sum_congr rfl fun p _ => ?_).trans
        (c27_sum_triple_eq (fun x u v w => v = x + u ∧ w = x + u + u)
          (fun x u => x + u) (fun x u => x + u + u) (by decide) (by decide)
          (a ⟨0, Finset.mem_singleton_self 0⟩) (b ⟨0, Finset.mem_singleton_self 0⟩))
      refine congr (congrArg (HMul.hMul : ℂ → ℂ → ℂ) ?_) (congrArg (starRingEnd ℂ) ?_) <;>
        simp [AME43, combineIdx, c27_complSing_equiv]
    · refine (Finset.sum_congr rfl fun p _ => ?_).trans
        (c27_sum_triple_eq (fun x u v w => v = u + x ∧ w = u + x + x)
          (fun x u => u + x) (fun x u => u + x + x) (by decide) (by decide)
          (a ⟨1, Finset.mem_singleton_self 1⟩) (b ⟨1, Finset.mem_singleton_self 1⟩))
      refine congr (congrArg (HMul.hMul : ℂ → ℂ → ℂ) ?_) (congrArg (starRingEnd ℂ) ?_) <;>
        simp [AME43, combineIdx, c27_complSing_equiv]
    · refine (Finset.sum_congr rfl fun p _ => ?_).trans
        (c27_sum_triple_eq (fun x u v w => x = u + v ∧ w = u + v + v)
          (fun x u => x - u) (fun x u => x + (x - u)) (by decide) (by decide)
          (a ⟨2, Finset.mem_singleton_self 2⟩) (b ⟨2, Finset.mem_singleton_self 2⟩))
      refine congr (congrArg (HMul.hMul : ℂ → ℂ → ℂ) ?_) (congrArg (starRingEnd ℂ) ?_) <;>
        simp [AME43, combineIdx, c27_complSing_equiv]
    · refine (Finset.sum_congr rfl fun p _ => ?_).trans
        (c27_sum_triple_eq (fun x u v w => w = u + v ∧ x = u + v + v)
          (fun x u => (x - u) + (x - u)) (fun x u => u + ((x - u) + (x - u)))
          (by decide) (by decide)
          (a ⟨3, Finset.mem_singleton_self 3⟩) (b ⟨3, Finset.mem_singleton_self 3⟩))
      refine congr (congrArg (HMul.hMul : ℂ → ℂ → ℂ) ?_) (congrArg (starRingEnd ℂ) ?_) <;>
        simp [AME43, combineIdx, c27_complSing_equiv]
  rw [hun]
  by_cases hab : a = b
  · simp [hab]; norm_num
  · simp [hab]

lemma c27_w4_split_01
    (a : (s : {s : Fin 4 // s ∈ ({0, 1} : Finset (Fin 4))}) → Fin 2)
    (c : (s : {s : Fin 4 // s ∉ ({0, 1} : Finset (Fin 4))}) → Fin 2) :
    W4 (@combineIdx 4 (fun _ => 2) ({0, 1} : Finset (Fin 4)) a c) =
      (if (a ⟨0, by decide⟩).val + (a ⟨1, by decide⟩).val = 0 then (1 : ℂ) else 0) *
      (if (c ⟨2, by decide⟩).val + (c ⟨3, by decide⟩).val = 1 then (1 : ℂ) else 0) +
      (if (a ⟨0, by decide⟩).val + (a ⟨1, by decide⟩).val = 1 then (1 : ℂ) else 0) *
      (if (c ⟨2, by decide⟩).val + (c ⟨3, by decide⟩).val = 0 then (1 : ℂ) else 0) := by
  have h0 : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
  have h2 : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
  have h3 : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
  simp only [W4, combineIdx, h0, h1, h2, h3, ↓reduceDIte]
  split_ifs <;> first | omega | norm_num

lemma c27_w4_split_12
    (a : (s : {s : Fin 4 // s ∈ ({1, 2} : Finset (Fin 4))}) → Fin 2)
    (c : (s : {s : Fin 4 // s ∉ ({1, 2} : Finset (Fin 4))}) → Fin 2) :
    W4 (@combineIdx 4 (fun _ => 2) ({1, 2} : Finset (Fin 4)) a c) =
      (if (a ⟨1, by decide⟩).val + (a ⟨2, by decide⟩).val = 0 then (1 : ℂ) else 0) *
      (if (c ⟨0, by decide⟩).val + (c ⟨3, by decide⟩).val = 1 then (1 : ℂ) else 0) +
      (if (a ⟨1, by decide⟩).val + (a ⟨2, by decide⟩).val = 1 then (1 : ℂ) else 0) *
      (if (c ⟨0, by decide⟩).val + (c ⟨3, by decide⟩).val = 0 then (1 : ℂ) else 0) := by
  have h0 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have h2 : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have h3 : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  simp only [W4, combineIdx, h0, h1, h2, h3, ↓reduceDIte]
  split_ifs <;> first | omega | norm_num

lemma c28_log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma c28_log_div_log2_le_one {n : ℕ} (hn : n ≤ 2) :
    Real.log (n : ℝ) / Real.log 2 ≤ 1 := by
  have hl2 : 0 < Real.log 2 := c28_log2_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.cast_zero, Real.log_zero, zero_div]
    norm_num
  · rw [div_le_one hl2]
    exact Real.log_le_log (Nat.cast_pos.mpr hn0) (by exact_mod_cast hn)

lemma c28_log4_div_log2 : Real.log (4 : ℝ) / Real.log 2 = 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt c28_log2_pos
  rw [h4, Real.log_pow]
  push_cast
  field_simp [hl2]

lemma c28_log9_div_log2 : Real.log (9 : ℝ) / Real.log 2 = 2 * (Real.log 3 / Real.log 2) := by
  have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h9, Real.log_pow]
  push_cast
  ring

lemma c28_log_nat_mono {m n : ℕ} (hmn : m ≤ n) :
    Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg n
  · exact Real.log_le_log (Nat.cast_pos.mpr hm) (by exact_mod_cast hmn)

lemma c28_herm_entropy_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    -∑ i : n, hA.eigenvalues i * Real.log (hA.eigenvalues i) / Real.log 2 =
    -∑ i : n, hB.eigenvalues i * Real.log (hB.eigenvalues i) / Real.log 2 := by
  subst hAB
  rfl

lemma c28_cutEntropy_of_rdm_diagonal {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (L : Finset (Fin 4))
    (d : ((s : {s : Fin 4 // s ∈ L}) → Fin (dim s.1)) → ℝ)
    (hρ : reducedDensityMatrix T L = Matrix.diagonal (fun i => (d i : ℂ))) :
    cutEntropy T L = -∑ i, d i * Real.log (d i) / Real.log 2 := by
  rw [c4_cutEntropy_eq_rdm_entropy,
    c28_herm_entropy_congr hρ (reducedDensityMatrix_isHermitian T L)
      (c9_hermitian_diagonal_isHermitian d)]
  exact c9_hermitian_entropy_diagonal d

lemma c28_cutEntropy_of_rdm_unif_const {q : ℕ} (T : Tensor 4 (fun _ => q)) (L : Finset (Fin 4))
    (hρ : reducedDensityMatrix T L =
      ((Fintype.card ((s : {s : Fin 4 // s ∈ L}) → Fin q) : ℂ)⁻¹) • 1) :
    cutEntropy T L = Real.log ((q ^ L.card : ℕ) : ℝ) / Real.log 2 := by
  rw [c24_cutEntropy_of_rdm_uniform T L hρ]
  have hcard : Fintype.card ((s : {s : Fin 4 // s ∈ L}) → Fin q) = q ^ L.card := by
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [hcard]

lemma c28_localFilterAct_mul {dim : Fin 4 → ℕ}
    (U A : ∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (T : Tensor 4 dim) :
    localFilterAct (fun s => U s * A s) T = localFilterAct U (localFilterAct A T) := by
  funext idx
  unfold localFilterAct
  simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

lemma c28_cutRankBound_localFilterAct_le {dim : Fin 4 → ℕ}
    (A : ∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (T : Tensor 4 dim) :
    squareCutRankBound (localFilterAct A T) ≤ squareCutRankBound T := by
  rw [c27_crb_eq, c27_crb_eq]
  have hL : ∀ L : Finset (Fin 4),
      Real.log (cutRank (localFilterAct A T) L : ℝ) / Real.log 2 ≤
        Real.log (cutRank T L : ℝ) / Real.log 2 := fun L =>
    div_le_div_of_nonneg_right
      (c28_log_nat_mono (c23_cutRank_localFilterAct_le A T L)) (le_of_lt c28_log2_pos)
  have hw1 : 0 ≤ w1 := le_of_lt c26_w1_pos
  have hw2 : 0 ≤ w2 := le_of_lt c26_w2_pos
  nlinarith [hL {0}, hL {1}, hL {2}, hL {3}, hL {0, 1}, hL {1, 2}]

lemma c28_w4_pair_cutRank_le :
    cutRank W4 ({0, 1} : Finset (Fin 4)) ≤ 2 ∧
      cutRank W4 ({1, 2} : Finset (Fin 4)) ≤ 2 := by
  constructor
  · let A : Matrix ((s : {s : Fin 4 // s ∈ ({0, 1} : Finset (Fin 4))}) → Fin 2) (Fin 2) ℂ :=
      fun a j => match j with
        | ⟨0, _⟩ => if (a ⟨0, by decide⟩).val + (a ⟨1, by decide⟩).val = 0 then 1 else 0
        | ⟨1, _⟩ => if (a ⟨0, by decide⟩).val + (a ⟨1, by decide⟩).val = 1 then 1 else 0
    let B : Matrix (Fin 2) ((s : {s : Fin 4 // s ∉ ({0, 1} : Finset (Fin 4))}) → Fin 2) ℂ :=
      fun j c => match j with
        | ⟨0, _⟩ => if (c ⟨2, by decide⟩).val + (c ⟨3, by decide⟩).val = 1 then 1 else 0
        | ⟨1, _⟩ => if (c ⟨2, by decide⟩).val + (c ⟨3, by decide⟩).val = 0 then 1 else 0
    have hfac : flattening W4 ({0, 1} : Finset (Fin 4)) = A * B := by
      ext a c
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact c27_w4_split_01 a c
    unfold cutRank
    rw [hfac]
    exact le_trans (Matrix.rank_mul_le_right A B)
      (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_height B)
  · let A : Matrix ((s : {s : Fin 4 // s ∈ ({1, 2} : Finset (Fin 4))}) → Fin 2) (Fin 2) ℂ :=
      fun a j => match j with
        | ⟨0, _⟩ => if (a ⟨1, by decide⟩).val + (a ⟨2, by decide⟩).val = 0 then 1 else 0
        | ⟨1, _⟩ => if (a ⟨1, by decide⟩).val + (a ⟨2, by decide⟩).val = 1 then 1 else 0
    let B : Matrix (Fin 2) ((s : {s : Fin 4 // s ∉ ({1, 2} : Finset (Fin 4))}) → Fin 2) ℂ :=
      fun j c => match j with
        | ⟨0, _⟩ => if (c ⟨0, by decide⟩).val + (c ⟨3, by decide⟩).val = 1 then 1 else 0
        | ⟨1, _⟩ => if (c ⟨0, by decide⟩).val + (c ⟨3, by decide⟩).val = 0 then 1 else 0
    have hfac : flattening W4 ({1, 2} : Finset (Fin 4)) = A * B := by
      ext a c
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact c27_w4_split_12 a c
    unfold cutRank
    rw [hfac]
    exact le_trans (Matrix.rank_mul_le_right A B)
      (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_height B)

lemma c28_w4_reg_le : qte_regSquareCroftonPrice W4 ≤ 2 := by
  have h1 := c24_qte_reg_le_cutRankBound W4 c26_w4_ne_zero
  have hcrb : squareCutRankBound W4 ≤ 2 := by
    rw [c27_crb_eq]
    have hs : ∀ k : Fin 4, Real.log (cutRank W4 {k} : ℝ) / Real.log 2 ≤ 1 := fun k =>
      c28_log_div_log2_le_one (by simpa only [pow_one] using c24_cutRank_qubit_singleton_le W4 k)
    have h01 : Real.log (cutRank W4 ({0, 1} : Finset (Fin 4)) : ℝ) / Real.log 2 ≤ 1 :=
      c28_log_div_log2_le_one c28_w4_pair_cutRank_le.1
    have h12 : Real.log (cutRank W4 ({1, 2} : Finset (Fin 4)) : ℝ) / Real.log 2 ≤ 1 :=
      c28_log_div_log2_le_one c28_w4_pair_cutRank_le.2
    have hw1 : 0 ≤ w1 := le_of_lt c26_w1_pos
    have hw2 : 0 ≤ w2 := le_of_lt c26_w2_pos
    have hsum := c26_w_sum_two
    nlinarith [hs 0, hs 1, hs 2, hs 3]
  linarith

def c28_singEquiv (k : Fin 4) :
    Fin 2 ≃ ((s : {s : Fin 4 // s ∈ ({k} : Finset (Fin 4))}) → Fin 2) where
  toFun x _ := x
  invFun f := f ⟨k, Finset.mem_singleton_self k⟩
  left_inv _ := rfl
  right_inv f := by
    funext ⟨s, hs⟩
    have hsk : s = k := Finset.mem_singleton.mp hs
    subst hsk
    rfl

lemma c28_quarter_entropy_eq :
    -((3 : ℝ) / 4 * Real.log ((3 : ℝ) / 4) / Real.log 2 +
      (1 : ℝ) / 4 * Real.log ((1 : ℝ) / 4) / Real.log 2) =
    2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2) := by
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt c28_log2_pos
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h := c28_log4_div_log2
    rw [div_eq_iff hl2] at h
    exact h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one, hl4]
  field_simp [hl2]
  ring

lemma c28_tensorNormSq_eq_sum_norm_sq (X : Tensor 4 (fun _ => 2)) :
    tensorNormSq X = ∑ idx : Fin 4 → Fin 2, ‖X idx‖ ^ 2 := by
  unfold tensorNormSq
  refine Finset.sum_congr rfl fun idx _ => ?_
  (try rw [Complex.normSq_eq_norm_sq]) <;> rfl

lemma c28_unitary_col_orth (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.conjTranspose * M = 1)
    (y z : Fin 2) :
    ∑ x : Fin 2, M x y * starRingEnd ℂ (M x z) = if y = z then 1 else 0 := by
  have h := congrFun (congrFun hM z) y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def] at h
  have h1 : (∑ x : Fin 2, M x y * starRingEnd ℂ (M x z)) =
      ∑ x : Fin 2, starRingEnd ℂ (M x z) * M x y :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h]
  by_cases hyz : y = z
  · subst hyz; simp only [↓reduceIte]
  · rw [if_neg (Ne.symm hyz), if_neg hyz]

lemma c28_unitary_prod_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ s, (U s).conjTranspose * U s = 1)
    (y z : ι → Fin 2) :
    ∑ x : ι → Fin 2,
      (∏ s : ι, U s (x s) (y s)) * starRingEnd ℂ (∏ s : ι, U s (x s) (z s)) =
      if y = z then 1 else 0 := by
  simp_rw [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s b => U s b (y s) * starRingEnd ℂ (U s b (z s)))]
  have hprod : (∏ s : ι, ∑ b : Fin 2, U s b (y s) * starRingEnd ℂ (U s b (z s))) =
      ∏ s : ι, (if y s = z s then (1 : ℂ) else 0) :=
    Finset.prod_congr rfl fun s _ => c28_unitary_col_orth (U s) (hU s) (y s) (z s)
  rw [hprod]
  by_cases hyz : y = z
  · subst hyz
    simp only [↓reduceIte, Finset.prod_const_one]
  · have ⟨s₀, hs₀⟩ : ∃ s₀, y s₀ ≠ z s₀ := by
      by_contra h
      push Not at h
      exact hyz (funext h)
    rw [if_neg hyz]
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀)

lemma c28_herm2_eig_trace_det {α : Type*} [Fintype α] [DecidableEq α]
    (e : Fin 2 ≃ α) (H : Matrix α α ℂ) (hH : H.IsHermitian) :
    hH.eigenvalues (e 0) + hH.eigenvalues (e 1) = (H (e 0) (e 0) + H (e 1) (e 1)).re ∧
    hH.eigenvalues (e 0) * hH.eigenvalues (e 1) =
      (H (e 0) (e 0) * H (e 1) (e 1) - H (e 0) (e 1) * H (e 1) (e 0)).re := by
  let U : Matrix α α ℂ := hH.eigenvectorUnitary
  let D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : H = U * D * star U := hH.spectral_theorem
  have hUU : star U * U = 1 := (Unitary.mem_iff.mp hH.eigenvectorUnitary.2).1
  have hUU' : U * star U = 1 := (Unitary.mem_iff.mp hH.eigenvectorUnitary.2).2
  constructor
  · have htr : H.trace = D.trace := by
      rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    have htrH : H.trace = H (e 0) (e 0) + H (e 1) (e 1) := by
      unfold Matrix.trace Matrix.diag
      rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    have htrD : D.trace = (hH.eigenvalues (e 0) : ℂ) + (hH.eigenvalues (e 1) : ℂ) := by
      unfold Matrix.trace Matrix.diag
      rw [← Equiv.sum_comp e, Fin.sum_univ_two]
      simp only [D, Matrix.diagonal_apply_eq, Function.comp_apply]
      rfl
    have h := congrArg Complex.re (htrD.symm.trans (htr.symm.trans htrH))
    simpa only [Complex.add_re, Complex.ofReal_re] using h
  · have hdet : H.det = D.det := by
      rw [hspec, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU',
        Matrix.det_one, one_mul]
    have hdetH : H.det = H (e 0) (e 0) * H (e 1) (e 1) - H (e 0) (e 1) * H (e 1) (e 0) := by
      rw [← Matrix.det_reindex_self e.symm H, Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    have hdetD : D.det = (hH.eigenvalues (e 0) : ℂ) * (hH.eigenvalues (e 1) : ℂ) := by
      rw [Matrix.det_diagonal, ← Equiv.prod_comp e, Fin.prod_univ_two]
      rfl
    have h := congrArg Complex.re (hdetD.symm.trans (hdet.symm.trans hdetH))
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h

lemma c29_localFilterAct_one {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    localFilterAct (fun s => (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ)) T = T := by
  funext idx
  simp only [localFilterAct, Matrix.one_apply]
  have hprod : ∀ j : (s : Fin 4) → Fin (dim s),
      (∏ s : Fin 4, (if idx s = j s then (1 : ℂ) else 0)) = if j = idx then 1 else 0 := by
    intro j
    by_cases h : j = idx
    · subst h; simp only [↓reduceIte, Finset.prod_const_one]
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]
      have ⟨s, hs⟩ : ∃ s, idx s ≠ j s := by
        by_contra hall; push Not at hall; exact h (funext fun s => (hall s).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right_iff.mpr (fun hc => absurd hc hs))
  simp_rw [hprod, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma c29_squareCroftonEntropy_zero {dim : Fin 4 → ℕ} :
    squareCroftonEntropy (0 : Tensor 4 dim) = 0 := by
  have hcut : ∀ L : Finset (Fin 4), cutEntropy (0 : Tensor 4 dim) L = 0 := by
    intro L
    have hρ : reducedDensityMatrix (0 : Tensor 4 dim) L =
        Matrix.diagonal (fun _ => ((0 : ℝ) : ℂ)) := by
      ext a₁ a₂
      simp only [reducedDensityMatrix, normalizeTensor, Pi.zero_apply, zero_div, zero_mul,
        Finset.sum_const_zero, Matrix.diagonal_apply, Complex.ofReal_zero, ite_self]
    rw [c28_cutEntropy_of_rdm_diagonal (0 : Tensor 4 dim) L (fun _ => 0) hρ]
    simp only [zero_mul, zero_div, Finset.sum_const_zero, neg_zero]
  rw [c27_sqEnt_eq, hcut, hcut, hcut, hcut, hcut, hcut]
  ring

lemma c29_cutRankBound_nonneg {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    0 ≤ squareCutRankBound T := by
  have hlog : ∀ n : ℕ, 0 ≤ Real.log (n : ℝ) / Real.log 2 := fun n => by
    apply div_nonneg _ (le_of_lt c28_log2_pos)
    rcases n with _ | n
    · simp only [Nat.cast_zero, Real.log_zero, le_refl]
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
  rw [c27_crb_eq]
  have hw1 := le_of_lt c26_w1_pos
  have hw2 := le_of_lt c26_w2_pos
  have h0 := hlog (cutRank T {0})
  have h1 := hlog (cutRank T {1})
  have h2 := hlog (cutRank T {2})
  have h3 := hlog (cutRank T {3})
  have h01 := hlog (cutRank T ({0, 1} : Finset (Fin 4)))
  have h12 := hlog (cutRank T ({1, 2} : Finset (Fin 4)))
  nlinarith

lemma c29_squareCroftonEntropy_le_cutRankBound {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    squareCroftonEntropy T ≤ squareCutRankBound T := by
  by_cases hT : T = 0
  · subst hT; rw [c29_squareCroftonEntropy_zero]; exact c29_cutRankBound_nonneg 0
  · rw [c27_sqEnt_eq, c27_crb_eq]
    have hw1 := le_of_lt c26_w1_pos
    have hw2 := le_of_lt c26_w2_pos
    have h0 := c24_cutEntropy_le_log_cutRank T hT {0}
    have h1 := c24_cutEntropy_le_log_cutRank T hT {1}
    have h2 := c24_cutEntropy_le_log_cutRank T hT {2}
    have h3 := c24_cutEntropy_le_log_cutRank T hT {3}
    have h01 := c24_cutEntropy_le_log_cutRank T hT ({0, 1} : Finset (Fin 4))
    have h12 := c24_cutEntropy_le_log_cutRank T hT ({1, 2} : Finset (Fin 4))
    nlinarith

lemma c29_squareCroftonPrice_le_of_bound {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (B : ℝ)
    (hB : ∀ A, squareCroftonEntropy (localFilterAct A T) ≤ B) :
    squareCroftonSup T ≤ B := by
  apply csSup_le
  · exact ⟨squareCroftonEntropy (localFilterAct (fun _ => 1) T), fun _ => 1,
      fun _ => isUnit_one, rfl⟩
  · rintro _ ⟨A, _, rfl⟩
    exact hB A

lemma c29_squareCroftonPrice_le_cutRankBound {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    squareCroftonSup T ≤ squareCutRankBound T := by
  apply c29_squareCroftonPrice_le_of_bound
  intro A
  exact (c29_squareCroftonEntropy_le_cutRankBound (localFilterAct A T)).trans
    (c28_cutRankBound_localFilterAct_le A T)

lemma c29_squareCroftonEntropy_le_price {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    squareCroftonEntropy T ≤ squareCroftonSup T := by
  have hbdd : BddAbove {v | ∃ A, localInvertible A ∧ v = squareCroftonEntropy (localFilterAct A T)} := by
    refine ⟨squareCutRankBound T, ?_⟩
    rintro _ ⟨A, _, rfl⟩
    exact (c29_squareCroftonEntropy_le_cutRankBound (localFilterAct A T)).trans
      (c28_cutRankBound_localFilterAct_le A T)
  exact le_csSup hbdd ⟨fun _ => 1, fun _ => isUnit_one, by rw [c29_localFilterAct_one]⟩

lemma c29_cluster4_entropy_eq :
    squareCroftonEntropy Cluster4 = 2 * Real.sqrt 2 := by
  have hs : ∀ k : Fin 4, cutEntropy Cluster4 ({k} : Finset (Fin 4)) = 1 := by
    intro k
    rw [c28_cutEntropy_of_rdm_unif_const Cluster4 ({k} : Finset (Fin 4))
      (c27_cluster4_rdm_singleton k)]
    simp only [Finset.card_singleton, pow_one, Nat.cast_ofNat]
    exact div_self (ne_of_gt c28_log2_pos)
  have h01 : cutEntropy Cluster4 ({0, 1} : Finset (Fin 4)) = 2 := by
    rw [c28_cutEntropy_of_rdm_unif_const Cluster4 ({0, 1} : Finset (Fin 4))
      c27_cluster4_rdm_01]
    have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    rw [hc]; norm_num; exact c28_log4_div_log2
  have h12 : cutEntropy Cluster4 ({1, 2} : Finset (Fin 4)) = 2 := by
    rw [c28_cutEntropy_of_rdm_unif_const Cluster4 ({1, 2} : Finset (Fin 4))
      c27_cluster4_rdm_12]
    have hc : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
    rw [hc]; norm_num; exact c28_log4_div_log2
  rw [c27_sqEnt_eq, hs 0, hs 1, hs 2, hs 3, h01, h12, w1, w2]
  ring

lemma c29_ame43_entropy_eq :
    squareCroftonEntropy AME43 = 2 * Real.sqrt 2 * (Real.log 3 / Real.log 2) := by
  have hs : ∀ k : Fin 4,
      cutEntropy AME43 ({k} : Finset (Fin 4)) = Real.log 3 / Real.log 2 := by
    intro k
    rw [c28_cutEntropy_of_rdm_unif_const AME43 ({k} : Finset (Fin 4))
      (c27_ame43_rdm_singleton k)]
    simp only [Finset.card_singleton, pow_one, Nat.cast_ofNat]
  have h01 : cutEntropy AME43 ({0, 1} : Finset (Fin 4)) = 2 * (Real.log 3 / Real.log 2) := by
    rw [c28_cutEntropy_of_rdm_unif_const AME43 ({0, 1} : Finset (Fin 4))
      c27_ame43_rdm_01]
    have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    rw [hc]; norm_num; exact c28_log9_div_log2
  have h12 : cutEntropy AME43 ({1, 2} : Finset (Fin 4)) = 2 * (Real.log 3 / Real.log 2) := by
    rw [c28_cutEntropy_of_rdm_unif_const AME43 ({1, 2} : Finset (Fin 4))
      c27_ame43_rdm_12]
    have hc : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
    rw [hc]; norm_num; exact c28_log9_div_log2
  rw [c27_sqEnt_eq, hs 0, hs 1, hs 2, hs 3, h01, h12, w1, w2]
  ring

lemma c29_cluster4_benchmark :
    squareCroftonSup Cluster4 = 2 * Real.sqrt 2 ∧
      qte_regSquareCroftonPrice Cluster4 = 2 * Real.sqrt 2 := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm c26_cluster4_reg_le ?_⟩
  · exact (c29_squareCroftonPrice_le_cutRankBound Cluster4).trans c26_cluster4_cutRankBound_le
  · exact c29_cluster4_entropy_eq ▸ c29_squareCroftonEntropy_le_price Cluster4
  · exact c29_cluster4_entropy_eq ▸ c24_squareCroftonEntropy_le_qte_reg Cluster4 c26_cluster4_ne_zero

lemma c29_ame43_benchmark :
    squareCroftonSup AME43 = 2 * Real.sqrt 2 * (Real.log 3 / Real.log 2) ∧
      qte_regSquareCroftonPrice AME43 = 2 * Real.sqrt 2 * (Real.log 3 / Real.log 2) := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm c26_ame43_reg_le ?_⟩
  · exact (c29_squareCroftonPrice_le_cutRankBound AME43).trans c26_ame43_cutRankBound_le
  · exact c29_ame43_entropy_eq ▸ c29_squareCroftonEntropy_le_price AME43
  · exact c29_ame43_entropy_eq ▸ c24_squareCroftonEntropy_le_qte_reg AME43 c26_ame43_ne_zero

lemma c29_binEnt_le_tangent (x p : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (hprod : x * (1 - x) ≤ p * (1 - p)) :
    -(x * Real.log x + (1 - x) * Real.log (1 - x)) ≤ 2 * Real.log 2 + (p - 1) * Real.log 3 := by
  set m := min x (1 - x)
  have hm_eq : x * Real.log x + (1 - x) * Real.log (1 - x) =
      m * Real.log m + (1 - m) * Real.log (1 - m) := by
    rcases le_total x (1 - x) with h | h
    · simp only [m, min_eq_left h]
    · simp only [m, min_eq_right h, sub_sub_cancel]; ring
  have hm0 : 0 ≤ m := le_min hx0 (by linarith)
  have hm_half : m ≤ 1 / 2 := by
    rcases le_total x (1 - x) with h | h
    · simp only [m, min_eq_left h]; linarith
    · simp only [m, min_eq_right h]; linarith
  have hm_prod : m * (1 - m) = x * (1 - x) := by
    rcases le_total x (1 - x) with h | h
    · simp only [m, min_eq_left h]
    · simp only [m, min_eq_right h, sub_sub_cancel]; ring
  have hmp : m ≤ p := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (m - p) * (1 - m - p) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [hm_eq]
  rcases eq_or_lt_of_le hm0 with hm_zero | hm_pos
  · rw [← hm_zero]
    simp only [zero_mul, sub_zero, one_mul, Real.log_one, add_zero, neg_zero]
    have h34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    nlinarith
  · have h1m_pos : 0 < 1 - m := by linarith
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 / 4 : ℝ) / m by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < (3 / 4 : ℝ) / (1 - m) by positivity)
    have h1' : m * Real.log ((1 / 4 : ℝ) / m) ≤ 1 / 4 - m := by
      have := mul_le_mul_of_nonneg_left h1 hm0
      have hm_ne : m ≠ 0 := ne_of_gt hm_pos
      linarith [show m * ((1 / 4 : ℝ) / m - 1) = 1 / 4 - m by field_simp]
    have h2' : (1 - m) * Real.log ((3 / 4 : ℝ) / (1 - m)) ≤ 3 / 4 - (1 - m) := by
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt h1m_pos)
      have h1m_ne : 1 - m ≠ 0 := ne_of_gt h1m_pos
      linarith [show (1 - m) * ((3 / 4 : ℝ) / (1 - m) - 1) = 3 / 4 - (1 - m) by field_simp]
    rw [Real.log_div (by norm_num) (ne_of_gt hm_pos),
        Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, hlog4] at h1'
    rw [Real.log_div (by norm_num) (ne_of_gt h1m_pos),
        Real.log_div (by norm_num) (by norm_num), hlog4] at h2'
    nlinarith

def c29_combEquiv (L : Finset (Fin 4)) :
    ((↥L → Fin 2) × ({s : Fin 4 // s ∉ L} → Fin 2)) ≃ (Fin 4 → Fin 2) where
  toFun p := combineIdx L p.1 p.2
  invFun idx := (fun s => idx s.1, fun s => idx s.1)
  left_inv p := by
    ext s
    · simp only [combineIdx, dif_pos s.2]
    · simp only [combineIdx, dif_neg s.2]
  right_inv idx := by
    funext s
    simp only [combineIdx]
    split_ifs <;> rfl

lemma c29_tensorNormSq_localFilterAct_unitary
    (U : (s : Fin 4) → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ s, (U s).conjTranspose * U s = 1) (X : Tensor 4 (fun _ => 2)) :
    tensorNormSq (localFilterAct U X) = tensorNormSq X := by
  rw [c28_tensorNormSq_eq_sum_norm_sq, c28_tensorNormSq_eq_sum_norm_sq]
  apply Complex.ofReal_injective
  push_cast
  have hmul : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  simp_rw [hmul, localFilterAct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner : ∀ l : Fin 4 → Fin 2,
      ∑ idx : Fin 4 → Fin 2,
        (∏ s, U s (idx s) (j s)) * X j * (starRingEnd ℂ (∏ s, U s (idx s) (l s)) * starRingEnd ℂ (X l)) =
      X j * starRingEnd ℂ (X l) * (if j = l then 1 else 0) := by
    intro l
    rw [← c28_unitary_prod_orth U hU j l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_; ring
  simp_rw [hinner, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

def c29_pair01Equiv : Fin 2 × Fin 2 ≃ (↥({0, 1} : Finset (Fin 4)) → Fin 2) where
  toFun p s := if s.1 = 0 then p.1 else p.2
  invFun f := (f ⟨0, by decide⟩, f ⟨1, by decide⟩)
  left_inv p := by ext <;> rfl
  right_inv f := by
    funext ⟨s, hs⟩
    fin_cases s <;> first | rfl | exact absurd hs (by decide)

def c29_compl01Equiv : Fin 2 × Fin 2 ≃ ({s : Fin 4 // s ∉ ({0, 1} : Finset (Fin 4))} → Fin 2) where
  toFun p s := if s.1 = 2 then p.1 else p.2
  invFun f := (f ⟨2, by decide⟩, f ⟨3, by decide⟩)
  left_inv p := by ext <;> rfl
  right_inv f := by
    funext ⟨s, hs⟩
    fin_cases s <;> first | rfl | exact absurd hs (by decide)

def c29_pair12Equiv : Fin 2 × Fin 2 ≃ (↥({1, 2} : Finset (Fin 4)) → Fin 2) where
  toFun p s := if s.1 = 1 then p.1 else p.2
  invFun f := (f ⟨1, by decide⟩, f ⟨2, by decide⟩)
  left_inv p := by ext <;> rfl
  right_inv f := by
    funext ⟨s, hs⟩
    fin_cases s <;> first | rfl | exact absurd hs (by decide)

def c29_compl12Equiv : Fin 2 × Fin 2 ≃ ({s : Fin 4 // s ∉ ({1, 2} : Finset (Fin 4))} → Fin 2) where
  toFun p s := if s.1 = 0 then p.1 else p.2
  invFun f := (f ⟨0, by decide⟩, f ⟨3, by decide⟩)
  left_inv p := by ext <;> rfl
  right_inv f := by
    funext ⟨s, hs⟩
    fin_cases s <;> first | rfl | exact absurd hs (by decide)

lemma c30_upper_tri_unitary (A : (s : Fin 4) → Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ U : (s : Fin 4) → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ s, (U s).conjTranspose * U s = 1) ∧ ∀ s, (U s * A s) 1 0 = 0 := by
  have h1 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U.conjTranspose * U = 1 ∧ (U * M) 1 0 = 0 := by
    intro M
    set a : ℂ := M 0 0
    set b : ℂ := M 1 0
    set r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
    by_cases hr : r = 0
    · refine ⟨1, by rw [Matrix.conjTranspose_one, Matrix.one_mul], ?_⟩
      have hsq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0 := by
        have h := Real.sq_sqrt (by positivity : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2)
        rw [show Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) = r from rfl, hr] at h
        linarith
      have hb : b = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]))
      rw [Matrix.one_mul]; exact hb
    · set rc : ℂ := (r : ℂ)
      have hrc : rc ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      have hstar_rc : starRingEnd ℂ rc = rc := Complex.conj_ofReal r
      have hsq : rc * rc = a * starRingEnd ℂ a + b * starRingEnd ℂ b := by
        rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
          ← Complex.ofReal_add]
        dsimp only [rc, r]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      let U : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
        match i, j with
        | 0, 0 => starRingEnd ℂ a / rc
        | 0, 1 => starRingEnd ℂ b / rc
        | 1, 0 => -b / rc
        | 1, 1 => a / rc
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
        fin_cases x; exact Or.inl rfl; exact Or.inr rfl
      refine ⟨U, ?_, ?_⟩
      · ext i j
        rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
        simp only [Matrix.conjTranspose_apply, Complex.star_def]
        rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
        · simp only [U, ↓reduceIte, map_div₀, map_neg, Complex.conj_conj, hstar_rc]
          field_simp [hrc]; linear_combination -hsq
        · simp only [U, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
            map_div₀, map_neg, Complex.conj_conj, hstar_rc]
          ring
        · simp only [U, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
            map_div₀, map_neg, Complex.conj_conj, hstar_rc]
          ring
        · simp only [U, ↓reduceIte, map_div₀, Complex.conj_conj, hstar_rc]
          field_simp [hrc]; linear_combination -hsq
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        change (-b / rc) * a + (a / rc) * b = 0
        ring
  exact ⟨fun s => Classical.choose (h1 (A s)),
    fun s => (Classical.choose_spec (h1 (A s))).1,
    fun s => (Classical.choose_spec (h1 (A s))).2⟩

lemma c30_unitary_kron_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Matrix (Fin 2) (Fin 2) ℂ) (hV : ∀ s, (V s).conjTranspose * V s = 1) :
    (Matrix.of (fun (a b : ι → Fin 2) => ∏ s, V s (a s) (b s))).conjTranspose *
      Matrix.of (fun (a b : ι → Fin 2) => ∏ s, V s (a s) (b s)) = 1 := by
  ext y z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hstep : ∀ x : ι → Fin 2,
      (Matrix.of (fun (a b : ι → Fin 2) => ∏ s, V s (a s) (b s))).conjTranspose y x *
        Matrix.of (fun (a b : ι → Fin 2) => ∏ s, V s (a s) (b s)) x z =
      ∏ s, (V s).conjTranspose (y s) (x s) * V s (x s) (z s) := fun x => by
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_prod,
      ← Finset.prod_mul_distrib]
  simp_rw [hstep]
  rw [← Fintype.prod_sum (fun s a => (V s).conjTranspose (y s) a * V s a (z s))]
  have hcol : ∀ s, ∑ a : Fin 2, (V s).conjTranspose (y s) a * V s a (z s) =
      if y s = z s then 1 else 0 := fun s => by
    have h := congr_fun (congr_fun (hV s) (y s)) (z s)
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hcol]
  by_cases hyz : y = z
  · subst hyz; simp only [↓reduceIte, Finset.prod_const_one]
  · simp only [hyz, ↓reduceIte]
    rcases Function.ne_iff.mp hyz with ⟨s, hs⟩
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, ↓reduceIte])

lemma c31_herm_entropy_of_sq_eq_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hsq : H * H = ((1 : ℝ) / 2) • H) (htr : (H.trace).re = 1) :
    -∑ i : ι, hH.eigenvalues i * Real.log (hH.eigenvalues i) / Real.log 2 = 1 := by
  have heig : ∀ i : ι, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 / 2 := by
    intro i
    let v : ι → ℂ := (hH.eigenvectorBasis i).ofLp
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm := hH.eigenvectorBasis.orthonormal.1 i
      have hbe : hH.eigenvectorBasis i = 0 := by ext j; exact congr_fun h0 j
      rw [hbe, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have h1 : H.mulVec v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    have h2 : (H * H).mulVec v = (hH.eigenvalues i * hH.eigenvalues i) • v := by
      rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul]
    have h3 : (H * H).mulVec v = ((1 / 2 : ℝ) * hH.eigenvalues i) • v := by
      have hsm : (((1 : ℝ) / 2) • H).mulVec v = ((1 : ℝ) / 2) • H.mulVec v := by
        funext j
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply,
          Complex.real_smul, Finset.mul_sum, mul_assoc]
      rw [hsq, hsm, h1, smul_smul]
    have h4 : (hH.eigenvalues i * hH.eigenvalues i - (1 / 2 : ℝ) * hH.eigenvalues i) • v = 0 := by
      rw [sub_smul, ← h2, ← h3, sub_self]
    rcases smul_eq_zero.mp h4 with hc | hc
    · have hmul : hH.eigenvalues i * (hH.eigenvalues i - 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | hhalf
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    · exact absurd hc hv_ne
  have hterm : ∀ i : ι,
      -(hH.eigenvalues i * Real.log (hH.eigenvalues i) / Real.log 2) = hH.eigenvalues i := by
    intro i
    rcases heig i with h0 | hhalf
    · rw [h0]; simp only [zero_mul, zero_div, neg_zero]
    · rw [hhalf, one_div, Real.log_inv]
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt c28_log2_pos
      field_simp [hlog2]
  have hsum_neg :
      -∑ i : ι, hH.eigenvalues i * Real.log (hH.eigenvalues i) / Real.log 2 =
        ∑ i : ι, hH.eigenvalues i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum_neg]
  have htr_eq := hH.trace_eq_sum_eigenvalues
  have hre : (H.trace).re = ∑ i, hH.eigenvalues i := by
    rw [htr_eq, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re (hH.eigenvalues i)
  linarith

lemma c31_cutEntropy_localFilterAct_unitary
    (U : (s : Fin 4) → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ s, (U s).conjTranspose * U s = 1)
    (X : Tensor 4 (fun _ => 2)) (L : Finset (Fin 4)) :
    cutEntropy (localFilterAct U X) L = cutEntropy X L := by
  let VL : Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ :=
    Matrix.of fun a a' => ∏ s : ↥L, U s.1 (a s) (a' s)
  let VR : Matrix ({s : Fin 4 // s ∉ L} → Fin 2) ({s : Fin 4 // s ∉ L} → Fin 2) ℂ :=
    Matrix.of fun b b' => ∏ s : {s : Fin 4 // s ∉ L}, U s.1 (b s) (b' s)
  let M : Matrix (↥L → Fin 2) ({s : Fin 4 // s ∉ L} → Fin 2) ℂ :=
    Matrix.of fun a b => normalizeTensor X (@combineIdx 4 (fun _ => 2) L a b)
  let M' : Matrix (↥L → Fin 2) ({s : Fin 4 // s ∉ L} → Fin 2) ℂ :=
    Matrix.of fun a b => normalizeTensor (localFilterAct U X) (@combineIdx 4 (fun _ => 2) L a b)
  have hVL1 : VL.conjTranspose * VL = 1 :=
    c30_unitary_kron_orth (fun s : ↥L => U s.1) (fun s => hU s.1)
  have hVL2 : VL * VL.conjTranspose = 1 := mul_eq_one_comm.mp hVL1
  have hVR1 : VR.conjTranspose * VR = 1 :=
    c30_unitary_kron_orth (fun s : {s : Fin 4 // s ∉ L} => U s.1) (fun s => hU s.1)
  have hnorm : tensorNormSq (localFilterAct U X) = tensorNormSq X :=
    c29_tensorNormSq_localFilterAct_unitary U hU X
  have hM' : M' = VL * M * VR.transpose := by
    ext a b
    simp only [M', M, VL, VR, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      normalizeTensor, hnorm, localFilterAct, div_eq_mul_inv]
    rw [Finset.sum_mul, ← Equiv.sum_comp (c29_combEquiv L), Fintype.sum_prod_type]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
    have hprod : (∏ s : Fin 4, U s (@combineIdx 4 (fun _ => 2) L a b s)
          (c29_combEquiv L (a', b') s)) =
        (∏ s : ↥L, U s.1 (a s) (a' s)) *
          (∏ s : {s : Fin 4 // s ∉ L}, U s.1 (b s) (b' s)) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun s => s ∈ L)]
      congr 1
      · refine Finset.prod_congr (by ext x; simp) fun s _ => ?_
        simp only [c29_combEquiv, Equiv.coe_fn_mk, combineIdx]
        split_ifs with hs
        · rfl
        · exact absurd s.2 hs
      · refine Finset.prod_congr (by ext x; simp) fun s _ => ?_
        simp only [c29_combEquiv, Equiv.coe_fn_mk, combineIdx]
        split_ifs with hs
        · exact absurd hs s.2
        · rfl
    rw [hprod]
    simp only [c29_combEquiv, Equiv.coe_fn_mk]
    ring
  have hRDM_X : reducedDensityMatrix X L = M * M.conjTranspose := by
    ext a₁ a₂; simp only [reducedDensityMatrix, M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hRDM_UX : reducedDensityMatrix (localFilterAct U X) L = M' * M'.conjTranspose := by
    ext a₁ a₂; simp only [reducedDensityMatrix, M', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hVRt : VR.transpose * VR.transpose.conjTranspose = 1 := by
    have h := congr_arg Matrix.transpose hVR1
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h
    have hct : VR.transpose.conjTranspose = VR.conjTranspose.transpose := by ext i j; rfl
    rw [hct]
    exact h
  let Q : Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ := VL.conjTranspose
  have hQ1 : Q.conjTranspose * Q = 1 := by simp only [Q, Matrix.conjTranspose_conjTranspose, hVL2]
  have hQ2 : Q * Q.conjTranspose = 1 := by simp only [Q, Matrix.conjTranspose_conjTranspose, hVL1]
  have hrdm : reducedDensityMatrix (localFilterAct U X) L =
      Q.conjTranspose * reducedDensityMatrix X L * Q := by
    rw [hRDM_UX, hRDM_X, hM', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Q, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc VR.transpose, hVRt, Matrix.one_mul]
  unfold cutEntropy
  rw [c28_herm_entropy_congr hrdm (reducedDensityMatrix_isHermitian _ L)
    (c9_hermitian_conj_unitary_isHermitian _ Q (reducedDensityMatrix_isHermitian X L))]
  exact c9_hermitian_entropy_conj_unitary _ Q (reducedDensityMatrix_isHermitian X L) hQ1 hQ2

lemma c31_w4_entropy_eq :
    squareCroftonEntropy W4 =
      4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 := by
  let mk4 : Fin 2 × Fin 2 × Fin 2 × Fin 2 → (Fin 4 → Fin 2) :=
    fun p s => if s = 0 then p.1 else if s = 1 then p.2.1 else if s = 2 then p.2.2.1 else p.2.2.2
  let e4 : Fin 2 × Fin 2 × Fin 2 × Fin 2 ≃ (Fin 4 → Fin 2) :=
    { toFun := mk4
      invFun := fun f => (f 0, f 1, f 2, f 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl }
  have hnorm : tensorNormSq W4 = 4 := by
    rw [c28_tensorNormSq_eq_sum_norm_sq, ← Equiv.sum_comp e4]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e4, Equiv.coe_fn_mk, mk4, W4,
      Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one]
    norm_num
  have hsqrt : Real.sqrt (tensorNormSq W4) = 2 := by rw [hnorm]; norm_num
  have hstar : ∀ idx, star (W4 idx / (2 : ℂ)) = W4 idx / (2 : ℂ) := by
    intro idx; unfold W4; split_ifs <;> simp
  have hsing : ∀ k : Fin 4, cutEntropy W4 {k} =
      2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2) := by
    intro k
    have hrdm : reducedDensityMatrix W4 ({k} : Finset (Fin 4)) =
        Matrix.diagonal (fun i =>
          ((if i ⟨k, Finset.mem_singleton_self k⟩ = 0 then (3 : ℝ) / 4 else 1 / 4 : ℝ) : ℂ)) := by
      ext a₁ a₂
      have hsum_eq : reducedDensityMatrix W4 ({k} : Finset (Fin 4)) a₁ a₂ =
          ∑ idx : Fin 4 → Fin 2,
            if idx k = a₁ ⟨k, Finset.mem_singleton_self k⟩ then
              (W4 idx / (2 : ℂ)) *
                (W4 (Function.update idx k (a₂ ⟨k, Finset.mem_singleton_self k⟩)) / (2 : ℂ))
            else 0 := by
        rw [← Equiv.sum_comp (c29_combEquiv ({k} : Finset (Fin 4))), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₁]
        · simp only [reducedDensityMatrix, normalizeTensor, hsqrt, Complex.ofReal_ofNat, hstar]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hcb : c29_combEquiv ({k} : Finset (Fin 4)) (a₁, b) =
              @combineIdx 4 (fun _ => 2) ({k} : Finset (Fin 4)) a₁ b := rfl
          have hk1 : c29_combEquiv ({k} : Finset (Fin 4)) (a₁, b) k =
              a₁ ⟨k, Finset.mem_singleton_self k⟩ := by
            rw [hcb]; simp only [combineIdx, Finset.mem_singleton_self, ↓reduceDIte]
          have hupd : Function.update (c29_combEquiv ({k} : Finset (Fin 4)) (a₁, b)) k
              (a₂ ⟨k, Finset.mem_singleton_self k⟩) =
              @combineIdx 4 (fun _ => 2) ({k} : Finset (Fin 4)) a₂ b := by
            rw [hcb]
            ext s
            by_cases hsk : s = k
            · subst hsk
              simp only [Function.update_self, combineIdx, Finset.mem_singleton_self, ↓reduceDIte]
            · rw [Function.update_of_ne hsk]
              have hmem : s ∉ ({k} : Finset (Fin 4)) := by simp [hsk]
              simp only [combineIdx, hmem, ↓reduceDIte]
          simp only [hk1, ↓reduceIte]
          rw [hupd, hcb]
        · intro a _ hne
          refine Finset.sum_eq_zero fun b _ => ?_
          have hk1 : c29_combEquiv ({k} : Finset (Fin 4)) (a, b) k =
              a ⟨k, Finset.mem_singleton_self k⟩ := by
            change @combineIdx 4 (fun _ => 2) ({k} : Finset (Fin 4)) a b k = _
            simp only [combineIdx, Finset.mem_singleton_self, ↓reduceDIte]
          split_ifs with h
          · exfalso
            rw [hk1] at h
            apply hne
            funext ⟨s, hs⟩
            have hsk : s = k := Finset.mem_singleton.mp hs
            subst hsk; exact h
          · rfl
        · intro h; exact absurd (Finset.mem_univ a₁) h
      rw [hsum_eq, ← Equiv.sum_comp e4]
      have hdiag : Matrix.diagonal (fun i : ↥({k} : Finset (Fin 4)) → Fin 2 =>
          ((if i ⟨k, Finset.mem_singleton_self k⟩ = 0 then (3 : ℝ) / 4 else 1 / 4 : ℝ) : ℂ)) a₁ a₂ =
          if a₁ ⟨k, Finset.mem_singleton_self k⟩ = a₂ ⟨k, Finset.mem_singleton_self k⟩ then
            ((if a₁ ⟨k, Finset.mem_singleton_self k⟩ = 0 then (3 : ℝ) / 4 else 1 / 4 : ℝ) : ℂ)
          else 0 := by
        rw [Matrix.diagonal_apply]
        have hiff : a₁ = a₂ ↔
            a₁ ⟨k, Finset.mem_singleton_self k⟩ = a₂ ⟨k, Finset.mem_singleton_self k⟩ :=
          ⟨fun h => congr_fun h _, fun h => by
            funext ⟨s, hs⟩; have hsk := Finset.mem_singleton.mp hs; subst hsk; exact h⟩
        by_cases h : a₁ = a₂
        · subst h; simp only [↓reduceIte]
        · have h' : a₁ ⟨k, Finset.mem_singleton_self k⟩ ≠ a₂ ⟨k, Finset.mem_singleton_self k⟩ :=
            mt hiff.mpr h
          simp only [h, h', ↓reduceIte]
      rw [hdiag]
      generalize a₁ ⟨k, Finset.mem_singleton_self k⟩ = x₁
      generalize a₂ ⟨k, Finset.mem_singleton_self k⟩ = x₂
      fin_cases k <;> fin_cases x₁ <;> fin_cases x₂ <;>
        (simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e4, Equiv.coe_fn_mk, mk4,
          Function.update_apply, W4, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one]
         norm_num)
    rw [c28_cutEntropy_of_rdm_diagonal W4 {k}
      (fun i => if i ⟨k, Finset.mem_singleton_self k⟩ = 0 then (3 : ℝ) / 4 else 1 / 4) hrdm]
    rw [← Equiv.sum_comp (c28_singEquiv k), Fin.sum_univ_two]
    simp only [c28_singEquiv, Equiv.coe_fn_mk, Fin.reduceEq, ↓reduceIte]
    exact c28_quarter_entropy_eq
  have hH01 : ∀ a₁ a₂, reducedDensityMatrix W4 ({0, 1} : Finset (Fin 4)) a₁ a₂ =
      (if (a₁ ⟨0, by decide⟩).val + (a₁ ⟨1, by decide⟩).val = 0 ∧
          (a₂ ⟨0, by decide⟩).val + (a₂ ⟨1, by decide⟩).val = 0 then (1 / 2 : ℂ)
       else if (a₁ ⟨0, by decide⟩).val + (a₁ ⟨1, by decide⟩).val = 1 ∧
          (a₂ ⟨0, by decide⟩).val + (a₂ ⟨1, by decide⟩).val = 1 then (1 / 4 : ℂ) else 0) := by
    intro a₁ a₂
    simp only [reducedDensityMatrix, normalizeTensor, hsqrt, Complex.ofReal_ofNat, hstar]
    rw [← Equiv.sum_comp c29_compl01Equiv, Fintype.sum_prod_type]
    simp only [c27_w4_split_01, c29_compl01Equiv, Equiv.coe_fn_mk, Fin.sum_univ_two,
      Fin.reduceEq, ↓reduceIte]
    generalize a₁ ⟨0, by decide⟩ = x0; generalize a₁ ⟨1, by decide⟩ = x1
    generalize a₂ ⟨0, by decide⟩ = y0; generalize a₂ ⟨1, by decide⟩ = y1
    fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;> norm_num
  have h01 : cutEntropy W4 ({0, 1} : Finset (Fin 4)) = 1 := by
    apply c31_herm_entropy_of_sq_eq_half _ (reducedDensityMatrix_isHermitian W4 _)
    · ext a₁ a₂
      rw [Matrix.mul_apply, ← Equiv.sum_comp c29_pair01Equiv, Fintype.sum_prod_type]
      simp only [Matrix.smul_apply, Complex.real_smul, hH01, c29_pair01Equiv, Equiv.coe_fn_mk,
        Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte]
      generalize a₁ ⟨0, by decide⟩ = x0; generalize a₁ ⟨1, by decide⟩ = x1
      generalize a₂ ⟨0, by decide⟩ = y0; generalize a₂ ⟨1, by decide⟩ = y1
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;> norm_num
    · rw [c3_reducedDensityMatrix_trace W4 c26_w4_ne_zero _, Complex.one_re]
  have hH12 : ∀ a₁ a₂, reducedDensityMatrix W4 ({1, 2} : Finset (Fin 4)) a₁ a₂ =
      (if (a₁ ⟨1, by decide⟩).val + (a₁ ⟨2, by decide⟩).val = 0 ∧
          (a₂ ⟨1, by decide⟩).val + (a₂ ⟨2, by decide⟩).val = 0 then (1 / 2 : ℂ)
       else if (a₁ ⟨1, by decide⟩).val + (a₁ ⟨2, by decide⟩).val = 1 ∧
          (a₂ ⟨1, by decide⟩).val + (a₂ ⟨2, by decide⟩).val = 1 then (1 / 4 : ℂ) else 0) := by
    intro a₁ a₂
    simp only [reducedDensityMatrix, normalizeTensor, hsqrt, Complex.ofReal_ofNat, hstar]
    rw [← Equiv.sum_comp c29_compl12Equiv, Fintype.sum_prod_type]
    simp only [c27_w4_split_12, c29_compl12Equiv, Equiv.coe_fn_mk, Fin.sum_univ_two,
      Fin.reduceEq, ↓reduceIte]
    generalize a₁ ⟨1, by decide⟩ = x0; generalize a₁ ⟨2, by decide⟩ = x1
    generalize a₂ ⟨1, by decide⟩ = y0; generalize a₂ ⟨2, by decide⟩ = y1
    fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;> norm_num
  have h12 : cutEntropy W4 ({1, 2} : Finset (Fin 4)) = 1 := by
    apply c31_herm_entropy_of_sq_eq_half _ (reducedDensityMatrix_isHermitian W4 _)
    · ext a₁ a₂
      rw [Matrix.mul_apply, ← Equiv.sum_comp c29_pair12Equiv, Fintype.sum_prod_type]
      simp only [Matrix.smul_apply, Complex.real_smul, hH12, c29_pair12Equiv, Equiv.coe_fn_mk,
        Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte]
      generalize a₁ ⟨1, by decide⟩ = x0; generalize a₁ ⟨2, by decide⟩ = x1
      generalize a₂ ⟨1, by decide⟩ = y0; generalize a₂ ⟨2, by decide⟩ = y1
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;> norm_num
    · rw [c3_reducedDensityMatrix_trace W4 c26_w4_ne_zero _, Complex.one_re]
  rw [c27_sqEnt_eq, hsing 0, hsing 1, hsing 2, hsing 3, h01, h12]
  ring

lemma c31_sing_entropy_le_tangent
    (Y : Tensor 4 (fun _ => 2)) (hY : Y ≠ 0) (k : Fin 4) :
    cutEntropy Y {k} ≤
      2 + ((reducedDensityMatrix Y {k} (c28_singEquiv k 1) (c28_singEquiv k 1)).re - 1) *
        (Real.log 3 / Real.log 2) := by
  let e := c28_singEquiv k
  let H := reducedDensityMatrix Y ({k} : Finset (Fin 4))
  let hH := reducedDensityMatrix_isHermitian Y ({k} : Finset (Fin 4))
  let x := hH.eigenvalues (e 0)
  let y := hH.eigenvalues (e 1)
  let p := (H (e 1) (e 1)).re
  have hx0 : 0 ≤ x := c3_reducedDensityMatrix_eigenvalues_nonneg Y {k} (e 0)
  have hy0 : 0 ≤ y := c3_reducedDensityMatrix_eigenvalues_nonneg Y {k} (e 1)
  have hxy : x + y = 1 := by
    have h := c19_sum_eig_equiv Y hY {k} e
    rw [Fin.sum_univ_two] at h
    exact h
  have hx1 : x ≤ 1 := by linarith
  have hy_eq : y = 1 - x := by linarith
  obtain ⟨htr, hdet⟩ := c28_herm2_eig_trace_det e H hH
  have hdiag_nn : ∀ a, 0 ≤ (H a a).re := by
    intro a
    simp only [H, reducedDensityMatrix, Complex.re_sum]
    refine Finset.sum_nonneg fun b _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hsum_diag : (H (e 0) (e 0)).re + p = 1 := by
    have h := htr; rw [Complex.add_re] at h; linarith
  have hp0 : 0 ≤ p := hdiag_nn (e 1)
  have hp1 : p ≤ 1 := by linarith [hdiag_nn (e 0)]
  have hprod : x * (1 - x) ≤ p * (1 - p) := by
    have h00_im : (H (e 0) (e 0)).im = 0 := by
      have h := congr_arg Complex.im (congr_fun (congr_fun hH (e 0)) (e 0))
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
      linarith
    have h11_im : (H (e 1) (e 1)).im = 0 := by
      have h := congr_arg Complex.im (congr_fun (congr_fun hH (e 1)) (e 1))
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
      linarith
    have h10 : H (e 1) (e 0) = star (H (e 0) (e 1)) :=
      (congr_fun (congr_fun hH (e 1)) (e 0)).symm
    rw [h10] at hdet
    simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      h00_im, h11_im] at hdet
    nlinarith [mul_self_nonneg (H (e 0) (e 1)).re, mul_self_nonneg (H (e 0) (e 1)).im]
  have htan := c29_binEnt_le_tangent x p hx0 hx1 hp0 hp1 hprod
  have hcut : cutEntropy Y {k} = -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2 := by
    rw [← c19_cutEntropy_eq_equiv Y {k} e, Fin.sum_univ_two]
    change -(x * Real.log x / Real.log 2 + y * Real.log y / Real.log 2) = _
    rw [hy_eq]; ring
  rw [hcut]
  have hdiv : -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2 ≤
      (2 * Real.log 2 + (p - 1) * Real.log 3) / Real.log 2 :=
    div_le_div_of_nonneg_right htan (le_of_lt c28_log2_pos)
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt c28_log2_pos
  have hrhs : (2 * Real.log 2 + (p - 1) * Real.log 3) / Real.log 2 =
      2 + (p - 1) * (Real.log 3 / Real.log 2) := by
    field_simp [hlog2]
  linarith

lemma c31_w4_normal_sing_bound
    (B : (s : Fin 4) → Matrix (Fin 2) (Fin 2) ℂ)
    (hB_tri : ∀ s, B s 1 0 = 0)
    (hB_ne : localFilterAct B W4 ≠ 0) :
    ∑ k : Fin 4, cutEntropy (localFilterAct B W4) {k} ≤
      4 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) := by
  let Y := localFilterAct B W4
  have hN : 0 < tensorNormSq Y := by
    rw [c28_tensorNormSq_eq_sum_norm_sq]
    have hex : ∃ idx : Fin 4 → Fin 2, Y idx ≠ 0 := by
      by_contra h
      exact hB_ne (funext fun idx => Classical.byContradiction fun hne => h ⟨idx, hne⟩)
    rcases hex with ⟨idx, hidx⟩
    have hpos : 0 < ‖Y idx‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hidx)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ => sq_nonneg ‖Y i‖) (Finset.mem_univ idx))
  let p : Fin 4 → ℝ := fun k => (reducedDensityMatrix Y {k} (c28_singEquiv k 1) (c28_singEquiv k 1)).re
  have hp_eq : ∀ k : Fin 4,
      p k = ‖Y (fun s => if s = k then 1 else 0)‖ ^ 2 / tensorNormSq Y := by
    intro k
    simp only [p, reducedDensityMatrix]
    rw [Finset.sum_eq_single (0 : {s : Fin 4 // s ∉ ({k} : Finset (Fin 4))} → Fin 2)]
    · have hidx : @combineIdx 4 (fun _ => 2) ({k} : Finset (Fin 4)) (c28_singEquiv k 1) 0 =
          (fun s => if s = k then 1 else 0) := by
        ext s
        by_cases hsk : s = k
        · subst hsk
          simp only [combineIdx, Finset.mem_singleton_self, ↓reduceDIte, c28_singEquiv,
            Equiv.coe_fn_mk, ↓reduceIte]
        · have hs : s ∉ ({k} : Finset (Fin 4)) := fun h => hsk (Finset.mem_singleton.mp h)
          simp only [combineIdx, hs, ↓reduceDIte, Pi.zero_apply, hsk, ↓reduceIte]
      rw [hidx]
      simp only [normalizeTensor, Complex.star_def, map_div₀, Complex.conj_ofReal]
      have hmul : Y (fun s => if s = k then 1 else 0) / (Real.sqrt (tensorNormSq Y) : ℂ) *
          (starRingEnd ℂ (Y (fun s => if s = k then 1 else 0)) / (Real.sqrt (tensorNormSq Y) : ℂ)) =
          ((‖Y (fun s => if s = k then 1 else 0)‖ ^ 2 / tensorNormSq Y : ℝ) : ℂ) := by
        rw [div_mul_div_comm, Complex.mul_conj, ← Complex.sq_norm,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hN), Complex.ofReal_div]
      rw [hmul, Complex.ofReal_re]
    · intro b _ hb0
      have hzero : Y (@combineIdx 4 (fun _ => 2) ({k} : Finset (Fin 4)) (c28_singEquiv k 1) b) = 0 := by
        apply c26_w4_upper_tri_support B hB_tri
        have hex : ∃ s : {s : Fin 4 // s ∉ ({k} : Finset (Fin 4))}, b s ≠ 0 := by
          by_contra h
          exact hb0 (funext fun s => Classical.byContradiction fun hne => h ⟨s, hne⟩)
        rcases hex with ⟨⟨s, hs⟩, hbs⟩
        have hbs1 : b ⟨s, hs⟩ = 1 := by
          have hlt := (b ⟨s, hs⟩).isLt
          have hne0 : (b ⟨s, hs⟩).val ≠ 0 := fun h0 => hbs (Fin.ext h0)
          exact Fin.ext (show (b ⟨s, hs⟩).val = 1 by omega)
        have hne : s ≠ k := fun h => hs (Finset.mem_singleton.mpr h)
        have hvk : (@combineIdx 4 (fun _ => 2) ({k} : Finset (Fin 4)) (c28_singEquiv k 1) b k).val = 1 := by
          simp only [combineIdx, Finset.mem_singleton_self, ↓reduceDIte, c28_singEquiv, Equiv.coe_fn_mk]
          rfl
        have hvs : (@combineIdx 4 (fun _ => 2) ({k} : Finset (Fin 4)) (c28_singEquiv k 1) b s).val = 1 := by
          simp only [combineIdx, hs, ↓reduceDIte, hbs1]
          rfl
        let f : Fin 4 → ℕ := fun i =>
          (@combineIdx 4 (fun _ => 2) ({k} : Finset (Fin 4)) (c28_singEquiv k 1) b i).val
        have hle2 : f k + f s ≤ ∑ i : Fin 4, f i := by
          rw [← Finset.sum_pair hne.symm]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        rw [Fin.sum_univ_four] at hle2
        change 2 ≤ f 0 + f 1 + f 2 + f 3
        change f k = 1 at hvk
        change f s = 1 at hvs
        omega
      simp only [normalizeTensor, hzero, zero_div, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_p : ∑ k : Fin 4, p k ≤ 1 := by
    let e : Fin 4 → (Fin 4 → Fin 2) := fun k s => if s = k then 1 else 0
    have hinj : Function.Injective e := by
      intro a b hab
      have h := congr_fun hab a
      by_cases heq : a = b
      · exact heq
      · simp only [e, heq, ↓reduceIte] at h
        exact absurd h (by decide)
    have hle : ∑ k : Fin 4, ‖Y (e k)‖ ^ 2 ≤ tensorNormSq Y := by
      rw [c28_tensorNormSq_eq_sum_norm_sq,
        ← Finset.sum_image (f := fun idx : Fin 4 → Fin 2 => ‖Y idx‖ ^ 2) (g := e)
          (fun _ _ _ _ h => hinj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hsum_eq : ∑ k : Fin 4, p k =
        (∑ k : Fin 4, ‖Y (e k)‖ ^ 2) / tensorNormSq Y := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => hp_eq k
    rw [hsum_eq]
    exact (div_le_one hN).mpr hle
  calc ∑ k : Fin 4, cutEntropy Y {k}
      ≤ ∑ k : Fin 4, (2 + (p k - 1) * (Real.log 3 / Real.log 2)) :=
        Finset.sum_le_sum fun k _ => c31_sing_entropy_le_tangent Y hB_ne k
    _ = 8 + ((∑ k : Fin 4, p k) - 4) * (Real.log 3 / Real.log 2) := by
        simp only [Fin.sum_univ_four]; ring
    _ ≤ 4 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) := by
        have hlog3 : 0 ≤ Real.log 3 / Real.log 2 :=
          div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt c28_log2_pos)
        nlinarith [hsum_p, hlog3]

lemma c31_w4_benchmark :
    squareCroftonSup W4 =
      4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 ∧
    4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 ≤
      qte_regSquareCroftonPrice W4 ∧
    qte_regSquareCroftonPrice W4 ≤ 2 := by
  have hlower : 4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 ≤
      squareCroftonSup W4 := by
    rw [← c31_w4_entropy_eq]
    exact c29_squareCroftonEntropy_le_price W4
  have hupper : squareCroftonSup W4 ≤
      4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 := by
    apply c29_squareCroftonPrice_le_of_bound
    intro A
    obtain ⟨U, hU, htri⟩ := c30_upper_tri_unitary A
    let B : (s : Fin 4) → Matrix (Fin 2) (Fin 2) ℂ := fun s => U s * A s
    have hEq : squareCroftonEntropy (localFilterAct A W4) =
        squareCroftonEntropy (localFilterAct B W4) := by
      have hmul : localFilterAct B W4 = localFilterAct U (localFilterAct A W4) :=
        c28_localFilterAct_mul U A W4
      rw [hmul, c27_sqEnt_eq, c27_sqEnt_eq]
      simp only [c31_cutEntropy_localFilterAct_unitary U hU]
    rw [hEq]
    by_cases hY : localFilterAct B W4 = 0
    · rw [hY, c29_squareCroftonEntropy_zero]
      have h34 : Real.log 3 ≤ 2 * Real.log 2 := by
        have h : Real.log 3 ≤ Real.log ((2 : ℝ) ^ 2) :=
          Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_pow] at h
        push_cast at h; linarith
      have hratio : Real.log 3 / Real.log 2 ≤ 2 := (div_le_iff₀ c28_log2_pos).mpr h34
      nlinarith [c26_w1_pos, c26_w2_pos]
    · have hsing := c31_w4_normal_sing_bound B htri hY
      rw [Fin.sum_univ_four] at hsing
      have hpair : ∀ L : Finset (Fin 4), cutRank W4 L ≤ 2 →
          cutEntropy (localFilterAct B W4) L ≤ 1 := by
        intro L hL
        have hle1 := c24_cutEntropy_le_log_cutRank (localFilterAct B W4) hY L
        have hle2 : cutRank (localFilterAct B W4) L ≤ 2 :=
          le_trans (c23_cutRank_localFilterAct_le B W4 L) hL
        rcases Nat.eq_zero_or_pos (cutRank (localFilterAct B W4) L) with hr0 | hrpos
        · rw [hr0, Nat.cast_zero, Real.log_zero, zero_div] at hle1; linarith
        · have hlog : Real.log (cutRank (localFilterAct B W4) L : ℝ) ≤ Real.log 2 :=
            Real.log_le_log (Nat.cast_pos.mpr hrpos) (by exact_mod_cast hle2)
          have hdiv : Real.log (cutRank (localFilterAct B W4) L : ℝ) / Real.log 2 ≤ 1 :=
            (div_le_one c28_log2_pos).mpr hlog
          linarith
      have h01 := hpair ({0, 1} : Finset (Fin 4)) c28_w4_pair_cutRank_le.1
      have h12 := hpair ({1, 2} : Finset (Fin 4)) c28_w4_pair_cutRank_le.2
      rw [c27_sqEnt_eq]
      have hw1 := mul_le_mul_of_nonneg_left hsing (le_of_lt c26_w1_pos)
      have hw2 := mul_le_mul_of_nonneg_left (add_le_add h01 h12) (le_of_lt c26_w2_pos)
      linarith
  refine ⟨le_antisymm hupper hlower, ?_, c28_w4_reg_le⟩
  rw [← c31_w4_entropy_eq]
  exact c24_squareCroftonEntropy_le_qte_reg W4 c26_w4_ne_zero

theorem qte_qit_benchmark_table :
    (squareCroftonSup (diagonal 4 2) = 2 ∧
      qte_regSquareCroftonPrice (diagonal 4 2) = 2) ∧
    (squareCroftonSup Cluster4 = 2 * Real.sqrt 2 ∧
      qte_regSquareCroftonPrice Cluster4 = 2 * Real.sqrt 2) ∧
    (squareCroftonSup AME43 = 2 * Real.sqrt 2 * (Real.log 3 / Real.log 2) ∧
      qte_regSquareCroftonPrice AME43 = 2 * Real.sqrt 2 * (Real.log 3 / Real.log 2)) ∧
    (squareCroftonSup W4 =
        4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 ∧
      4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 ≤
        qte_regSquareCroftonPrice W4 ∧
      qte_regSquareCroftonPrice W4 ≤ 2) ∧
    (squareCroftonSup Bmix ≤ (221 : ℝ) / 100 ∧
      (222 : ℝ) / 100 < qte_regSquareCroftonPrice Bmix) := by
  exact ⟨c26_ghz4_benchmark, c29_cluster4_benchmark, c29_ame43_benchmark,
    c31_w4_benchmark, c27_bmix_benchmark⟩

lemma c32_cutRank_tnContract_le {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (L : Finset (Fin 4)) (A : Finset V)
    (hA : ∀ s : Fin 4, N.bdry s ∈ A ↔ s ∈ L) :
    cutRank (tnContract N) L ≤ rtCutBond N A := by
  let M : Matrix ((s : {s : Fin 4 // s ∈ L}) → Fin (d s.1))
      ((s : {s : Fin 4 // s ∉ L}) → Fin (d s.1)) ℂ :=
    Matrix.of fun a b => tnContract N (combineIdx L a b)
  change M.rank ≤ rtCutBond N A
  by_cases hR : Nonempty ((s : {s : Fin 4 // s ∈ L}) → Fin (d s.1))
  swap
  · have h0 : Fintype.card ((s : {s : Fin 4 // s ∈ L}) → Fin (d s.1)) = 0 :=
      Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hR)
    exact (c23_matrix_rank_le_card_rows M).trans (h0 ▸ Nat.zero_le _)
  by_cases hC : Nonempty ((s : {s : Fin 4 // s ∉ L}) → Fin (d s.1))
  swap
  · let Z1 : Matrix ((s : {s : Fin 4 // s ∈ L}) → Fin (d s.1)) (Fin 0) ℂ := 0
    let Z2 : Matrix (Fin 0) ((s : {s : Fin 4 // s ∉ L}) → Fin (d s.1)) ℂ := 0
    have hM0 : M = Z1 * Z2 := by ext a b; exact (hC ⟨b⟩).elim
    calc M.rank = (Z1 * Z2).rank := by rw [hM0]
      _ ≤ Z2.rank := Matrix.rank_mul_le_right Z1 Z2
      _ ≤ Fintype.card (Fin 0) := c23_matrix_rank_le_card_rows Z2
      _ ≤ rtCutBond N A := Nat.zero_le _
  let a₀ := Classical.choice hR
  let b₀ := Classical.choice hC
  let cutE := cutEdges N A
  let inE : Finset E := Finset.univ.filter (fun e => N.src e ∈ A ∧ N.dst e ∈ A)
  let outE : Finset E := Finset.univ.filter (fun e => N.src e ∉ A ∧ N.dst e ∉ A)
  let Γ := (e : ↥cutE) → Fin (N.bondDim e.1)
  let I := (e : ↥inE) → Fin (N.bondDim e.1)
  let O := (e : ↥outE) → Fin (N.bondDim e.1)
  have hmem_out : ∀ e : E, e ∉ cutE → e ∉ inE → e ∈ outE := by
    intro e h1 h2
    simp only [cutE, cutEdges, inE, outE, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
    by_cases hs : N.src e ∈ A <;> by_cases hd : N.dst e ∈ A <;> simp_all
  let glue : Γ → I → O → ((e : E) → Fin (N.bondDim e)) := fun γ βi βo e =>
    if h1 : e ∈ cutE then γ ⟨e, h1⟩
    else if h2 : e ∈ inE then βi ⟨e, h2⟩
    else βo ⟨e, hmem_out e h1 h2⟩
  let eSplit : (Γ × I × O) ≃ ((e : E) → Fin (N.bondDim e)) :=
    { toFun := fun p => glue p.1 p.2.1 p.2.2
      invFun := fun α => (fun e => α e.1, fun e => α e.1, fun e => α e.1)
      left_inv := fun ⟨γ, βi, βo⟩ => by
        refine Prod.ext (funext fun ⟨e, he⟩ => ?_) (Prod.ext (funext fun ⟨e, he⟩ => ?_) (funext fun ⟨e, he⟩ => ?_))
        · simp [glue, he]
        · have hnc : e ∉ cutE := by
            simp only [cutE, cutEdges, inE, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; tauto
          simp [glue, hnc, he]
        · have hnc : e ∉ cutE := by
            simp only [cutE, cutEdges, outE, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; tauto
          have hni : e ∉ inE := by
            simp only [inE, outE, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; tauto
          simp [glue, hnc, hni]
      right_inv := fun α => funext fun e => by dsimp only [glue]; split_ifs <;> rfl }
  let βi₀ : I := fun e => ⟨0, N.bondDim_pos e.1⟩
  let βo₀ : O := fun e => ⟨0, N.bondDim_pos e.1⟩
  let P : Matrix ((s : {s : Fin 4 // s ∈ L}) → Fin (d s.1)) Γ ℂ :=
    Matrix.of fun a γ => ∑ βi : I, ∏ v ∈ A, N.vertex v (glue γ βi βo₀) (combineIdx L a b₀)
  let Q : Matrix Γ ((s : {s : Fin 4 // s ∉ L}) → Fin (d s.1)) ℂ :=
    Matrix.of fun γ b => ∑ βo : O, ∏ v ∈ Aᶜ, N.vertex v (glue γ βi₀ βo) (combineIdx L a₀ b)
  have hM : M = P * Q := by
    ext a b
    simp only [M, Matrix.of_apply, Matrix.mul_apply, P, Q, tnContract]
    have hsum : (∑ α : (e : E) → Fin (N.bondDim e), ∏ v : V, N.vertex v α (combineIdx L a b)) =
        ∑ p : Γ × I × O, ∏ v : V, N.vertex v (glue p.1 p.2.1 p.2.2) (combineIdx L a b) :=
      (Fintype.sum_equiv eSplit _ _ (fun _ => rfl)).symm
    rw [hsum]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun βi _ => Finset.sum_congr rfl fun βo _ => ?_
    rw [← Finset.prod_mul_prod_compl A]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => N.vertex_local v _ _ _ _ (fun e he => ?_) (fun s hs => ?_)
      · dsimp only [glue]; split_ifs with h1 h2
        · rfl
        · rfl
        · exfalso
          have ho := hmem_out e h1 h2
          simp only [outE, Finset.mem_filter, Finset.mem_univ, true_and] at ho
          rcases he with rfl | rfl
          · exact ho.1 hv
          · exact ho.2 hv
      · have hsL : s ∈ L := (hA s).mp (hs.symm ▸ hv)
        dsimp only [combineIdx]
        split_ifs
        rfl
    · refine Finset.prod_congr rfl fun v hv => N.vertex_local v _ _ _ _ (fun e he => ?_) (fun s hs => ?_)
      · have hv' : v ∉ A := Finset.mem_compl.mp hv
        dsimp only [glue]; split_ifs with h1 h2
        · rfl
        · exfalso
          simp only [inE, Finset.mem_filter, Finset.mem_univ, true_and] at h2
          rcases he with rfl | rfl
          · exact hv' h2.1
          · exact hv' h2.2
        · rfl
      · have hsL : s ∉ L := fun h => (Finset.mem_compl.mp hv) (hs ▸ (hA s).mpr h)
        dsimp only [combineIdx]
        split_ifs
        rfl
  calc M.rank = (P * Q).rank := by rw [hM]
    _ ≤ Q.rank := Matrix.rank_mul_le_right P Q
    _ ≤ Fintype.card Γ := c23_matrix_rank_le_card_rows Q
    _ = rtCutBond N A := by
        simp only [Γ, Fintype.card_pi, Fintype.card_fin, rtCutBond, cutE, Finset.prod_coe_sort]

lemma c32_rtCutArea_eq_log_bond {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (A : Finset V) :
    rtCutArea N A = Real.log (rtCutBond N A : ℝ) / Real.log 2 := by
  unfold rtCutArea rtCutBond
  rw [Nat.cast_prod, Real.log_prod (fun e _ => by exact_mod_cast (N.bondDim_pos e).ne'), Finset.sum_div]

lemma c32_rtMinCutBond_pos {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (hinj : Function.Injective N.bdry)
    (L : Finset (Fin 4)) : 0 < rtMinCutBond N hinj L := by
  have h1 : 1 ≤ rtMinCutBond N hinj L :=
    Finset.le_inf' (homologousCuts_nonempty N hinj L) (rtCutBond N) fun _ _ =>
      Finset.prod_pos fun e _ => N.bondDim_pos e
  omega

lemma c32_log_cutRank_le_rtMinCutArea {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (hinj : Function.Injective N.bdry)
    (L : Finset (Fin 4)) :
    Real.log (cutRank (tnContract N) L : ℝ) / Real.log 2 ≤ rtMinCutArea N hinj L := by
  have hr : cutRank (tnContract N) L ≤ rtMinCutBond N hinj L :=
    Finset.le_inf' _ _ (fun A hA => c32_cutRank_tnContract_le N L A (Finset.mem_filter.mp hA).2)
  have hm : 1 ≤ rtMinCutBond N hinj L := c32_rtMinCutBond_pos N hinj L
  unfold rtMinCutArea
  rcases Nat.eq_zero_or_pos (cutRank (tnContract N) L) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) c28_log2_pos.le
  · exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hr)) c28_log2_pos.le

lemma c32_crofton_le_rt_universal {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (hinj : Function.Injective N.bdry)
    (hne : tnContract N ≠ 0) :
    squareCroftonSup (tnContract N) ≤ rtCroftonBound N hinj ∧
    qte_regSquareCroftonPrice (tnContract N) ≤ rtCroftonBound N hinj ∧
    (∀ (L : Finset (Fin 4)) (A : Finset V), (∀ s, N.bdry s ∈ A ↔ s ∈ L) →
      rtMinCutArea N hinj L ≤ rtCutArea N A) := by
  have hbound : squareCutRankBound (tnContract N) ≤ rtCroftonBound N hinj := by
    have h0 := c32_log_cutRank_le_rtMinCutArea N hinj {0}
    have h1 := c32_log_cutRank_le_rtMinCutArea N hinj {1}
    have h2 := c32_log_cutRank_le_rtMinCutArea N hinj {2}
    have h3 := c32_log_cutRank_le_rtMinCutArea N hinj {3}
    have h01 := c32_log_cutRank_le_rtMinCutArea N hinj {0, 1}
    have h12 := c32_log_cutRank_le_rtMinCutArea N hinj {1, 2}
    have hw1 := c26_w1_pos
    have hw2 := c26_w2_pos
    change w1 * _ + w2 * _ ≤ w1 * _ + w2 * _
    nlinarith
  refine ⟨(c29_squareCroftonPrice_le_cutRankBound _).trans hbound,
    (c24_qte_reg_le_cutRankBound _ hne).trans hbound, fun L A hA => ?_⟩
  rw [c32_rtCutArea_eq_log_bond, rtMinCutArea]
  have hmem : A ∈ homologousCuts N L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
  have hle : rtMinCutBond N hinj L ≤ rtCutBond N A := Finset.inf'_le (rtCutBond N) hmem
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast c32_rtMinCutBond_pos N hinj L) (by exact_mod_cast hle))
    c28_log2_pos.le

lemma c32_ame43Net_contract : tnContract ame43Net = AME43 := by
  funext x
  unfold tnContract
  let α₀ : (e : Fin 4) → Fin (ame43Net.bondDim e) := x
  rw [Finset.sum_eq_single α₀]
  · rw [Fin.prod_univ_five]
    have hv : ∀ k : Fin 4, ame43Net.vertex k.castSucc α₀ x = 1 := fun k => by
      have hlt : k.castSucc.val < 4 := k.isLt
      dsimp only [ame43Net, α₀]
      rw [dif_pos hlt, if_pos rfl]
    have h4 : ame43Net.vertex 4 α₀ x = AME43 x := by
      have hn : ¬ (4 : Fin 5).val < 4 := by decide
      dsimp only [ame43Net, α₀]
      simp only [hn, ↓reduceDIte]
    change ame43Net.vertex (0 : Fin 4).castSucc α₀ x *
      ame43Net.vertex (1 : Fin 4).castSucc α₀ x *
      ame43Net.vertex (2 : Fin 4).castSucc α₀ x *
      ame43Net.vertex (3 : Fin 4).castSucc α₀ x *
      ame43Net.vertex 4 α₀ x = AME43 x
    rw [hv 0, hv 1, hv 2, hv 3, h4]
    simp only [one_mul]
  · intro α _ hne
    have ⟨k, hk⟩ : ∃ k : Fin 4, α k ≠ x k := by
      by_contra h
      exact hne (funext fun k => Classical.byContradiction fun hk => h ⟨k, hk⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ k.castSucc) ?_
    have hlt : k.castSucc.val < 4 := k.isLt
    dsimp only [ame43Net]
    simp only [hlt, ↓reduceDIte]
    split_ifs with h
    · exact (hk h).elim
    · rfl
  · intro hx; exact (hx (Finset.mem_univ _)).elim

lemma c32_ame43Net_cutBond (L : Finset (Fin 4)) (A : Finset (Fin 5))
    (hA : ∀ s : Fin 4, s.castSucc ∈ A ↔ s ∈ L) :
    rtCutBond ame43Net A = if (4 : Fin 5) ∈ A then 3 ^ Lᶜ.card else 3 ^ L.card := by
  unfold rtCutBond
  split_ifs with h4
  · have hE : cutEdges ame43Net A = Lᶜ := by
      ext e
      rw [cutEdges, Finset.mem_filter, Finset.mem_compl]
      simp only [Finset.mem_univ, true_and]
      change (e.castSucc ∈ A ∧ (4 : Fin 5) ∉ A) ∨ (e.castSucc ∉ A ∧ (4 : Fin 5) ∈ A) ↔ e ∉ L
      rw [hA e]; tauto
    rw [hE]
    change (∏ _e ∈ Lᶜ, (3 : ℕ)) = 3 ^ Lᶜ.card
    exact Finset.prod_const 3
  · have hE : cutEdges ame43Net A = L := by
      ext e
      rw [cutEdges, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      change (e.castSucc ∈ A ∧ (4 : Fin 5) ∉ A) ∨ (e.castSucc ∉ A ∧ (4 : Fin 5) ∈ A) ↔ e ∈ L
      rw [hA e]; tauto
    rw [hE]
    change (∏ _e ∈ L, (3 : ℕ)) = 3 ^ L.card
    exact Finset.prod_const 3

lemma c32_rt_saturation_ame43 :
    tnContract ame43Net = AME43 ∧
    squareCroftonSup (tnContract ame43Net) =
      rtCroftonBound ame43Net ame43Net_bdry_inj ∧
    qte_regSquareCroftonPrice (tnContract ame43Net) =
      rtCroftonBound ame43Net ame43Net_bdry_inj ∧
    rtCroftonBound ame43Net ame43Net_bdry_inj =
      2 * Real.sqrt 2 * (Real.log 3 / Real.log 2) := by
  have hsing : ∀ k : Fin 4, rtMinCutBond ame43Net ame43Net_bdry_inj {k} = 3 := by
    intro k
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun A hA => ?_)
    · have hmem : ({k} : Finset (Fin 4)).image ame43Net.bdry ∈
          homologousCuts ame43Net {k} := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
        simp only [Finset.mem_image, Finset.mem_singleton]
        exact ⟨fun ⟨t, ht, hts⟩ => ame43Net_bdry_inj hts ▸ ht, fun hs => ⟨s, hs, rfl⟩⟩
      have h4 : (4 : Fin 5) ∉ ({k} : Finset (Fin 4)).image ame43Net.bdry := by
        fin_cases k <;> decide
      calc rtMinCutBond ame43Net ame43Net_bdry_inj {k}
          ≤ rtCutBond ame43Net (({k} : Finset (Fin 4)).image ame43Net.bdry) :=
            Finset.inf'_le _ hmem
        _ = 3 := by
            rw [c32_ame43Net_cutBond {k} _ (Finset.mem_filter.mp hmem).2]
            simp only [h4, ↓reduceIte, Finset.card_singleton, pow_one]
    · rw [c32_ame43Net_cutBond {k} A (Finset.mem_filter.mp hA).2]
      split_ifs
      · have : ({k} : Finset (Fin 4))ᶜ.card = 3 := by rw [Finset.card_compl]; simp
        rw [this]; norm_num
      · simp
  have hpair : ∀ L : Finset (Fin 4), L.card = 2 →
      rtMinCutBond ame43Net ame43Net_bdry_inj L = 9 := by
    intro L hL
    have hconst : ∀ A ∈ homologousCuts ame43Net L, rtCutBond ame43Net A = 9 := by
      intro A hA
      rw [c32_ame43Net_cutBond L A (Finset.mem_filter.mp hA).2]
      split_ifs
      · have : Lᶜ.card = 2 := by rw [Finset.card_compl, hL]; decide
        rw [this]; norm_num
      · rw [hL]; norm_num
    obtain ⟨A, hA⟩ := homologousCuts_nonempty ame43Net ame43Net_bdry_inj L
    exact le_antisymm ((Finset.inf'_le _ hA).trans_eq (hconst A hA))
      (Finset.le_inf' _ _ fun B hB => (hconst B hB).ge)
  have hRT : rtCroftonBound ame43Net ame43Net_bdry_inj =
      2 * Real.sqrt 2 * (Real.log 3 / Real.log 2) := by
    unfold rtCroftonBound rtMinCutArea
    rw [hsing 0, hsing 1, hsing 2, hsing 3, hpair {0, 1} (by decide), hpair {1, 2} (by decide)]
    have hlog9 : Real.log ((9 : ℕ) : ℝ) = 2 * Real.log 3 := by
      have : ((9 : ℕ) : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [hlog9]
    unfold w1 w2
    push_cast; ring
  refine ⟨c32_ame43Net_contract, ?_, ?_, hRT⟩
  · rw [c32_ame43Net_contract, hRT]; exact c29_ame43_benchmark.1
  · rw [c32_ame43Net_contract, hRT]; exact c29_ame43_benchmark.2

lemma c32_rt_bulk_homology_gain :
    tnContract hbridgeNet ≠ 0 ∧
    rtMinCutArea hbridgeNet hbridgeNet_bdry_inj {0, 1} ≤ 1 ∧
    rtCutArea hbridgeNet (({0, 1} : Finset (Fin 4)).image hbridgeNet.bdry) = 2 ∧
    rtMinCutArea hbridgeNet hbridgeNet_bdry_inj {0, 1} <
      rtCutArea hbridgeNet (({0, 1} : Finset (Fin 4)).image hbridgeNet.bdry) := by
  have hne : tnContract hbridgeNet ≠ 0 := by
    intro h0
    have hval := congrFun h0 (fun _ => 0)
    have h1 : tnContract hbridgeNet (fun _ => 0) = 1 := by
      unfold tnContract
      let α₀ : (e : Fin 5) → Fin (hbridgeNet.bondDim e) :=
        fun e => ⟨0, hbridgeNet.bondDim_pos e⟩
      rw [Finset.sum_eq_single α₀]
      · exact Finset.prod_eq_one fun v _ => by
          fin_cases v <;> simp [hbridgeNet, α₀, Fin.ext_iff]
      · intro α _ hα
        have ⟨e, he⟩ : ∃ e : Fin 5, (α e).val ≠ 0 := by
          by_contra h
          exact hα (funext fun e => Fin.ext (Classical.byContradiction fun he => h ⟨e, he⟩))
        by_cases h0' : (α 0).val = 0
        · fin_cases e
          · change (α 0).val ≠ 0 at he; exact (he h0').elim
          · change (α 1).val ≠ 0 at he
            refine Finset.prod_eq_zero (Finset.mem_univ (⟨1, by decide⟩ : Fin 6)) ?_
            dsimp only [hbridgeNet]; split_ifs with h
            · exact (he (congrArg Fin.val h)).elim
            · rfl
          · change (α 2).val ≠ 0 at he
            refine Finset.prod_eq_zero (Finset.mem_univ (⟨2, by decide⟩ : Fin 6)) ?_
            dsimp only [hbridgeNet]; split_ifs with h
            · exact (he (congrArg Fin.val h)).elim
            · rfl
          · change (α 3).val ≠ 0 at he
            refine Finset.prod_eq_zero (Finset.mem_univ (⟨3, by decide⟩ : Fin 6)) ?_
            dsimp only [hbridgeNet]; split_ifs with h
            · exact (he (congrArg Fin.val h)).elim
            · rfl
          · change (α 4).val ≠ 0 at he
            refine Finset.prod_eq_zero (Finset.mem_univ (⟨4, by decide⟩ : Fin 6)) ?_
            dsimp only [hbridgeNet]; split_ifs with h
            · exact (he ((congrArg Fin.val h.1).symm.trans h0')).elim
            · rfl
        · refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by decide⟩ : Fin 6)) ?_
          dsimp only [hbridgeNet]; split_ifs with h
          · exact (h0' (congrArg Fin.val h)).elim
          · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1] at hval
    exact one_ne_zero hval
  have hbulk_cut : cutEdges hbridgeNet ({0, 1, 4} : Finset (Fin 6)) = {4} := by decide
  have hbulk_area : rtCutArea hbridgeNet ({0, 1, 4} : Finset (Fin 6)) = 1 := by
    unfold rtCutArea
    rw [hbulk_cut, Finset.sum_singleton]
    exact div_self c28_log2_pos.ne'
  have hmin_le : rtMinCutArea hbridgeNet hbridgeNet_bdry_inj {0, 1} ≤ 1 := by
    rw [← hbulk_area]
    exact (c32_crofton_le_rt_universal hbridgeNet hbridgeNet_bdry_inj hne).2.2
      {0, 1} {0, 1, 4} (fun s => by fin_cases s <;> decide)
  have hbdry_cut : cutEdges hbridgeNet
      (({0, 1} : Finset (Fin 4)).image hbridgeNet.bdry) = {0, 1} := by decide
  have hbdry_area : rtCutArea hbridgeNet
      (({0, 1} : Finset (Fin 4)).image hbridgeNet.bdry) = 2 := by
    unfold rtCutArea
    rw [hbdry_cut, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)]
    have h1 : Real.log ((2 : ℕ) : ℝ) / Real.log 2 = 1 := by
      simpa using div_self c28_log2_pos.ne'
    change Real.log ((2 : ℕ) : ℝ) / Real.log 2 + Real.log ((2 : ℕ) : ℝ) / Real.log 2 = 2
    rw [h1]; norm_num
  exact ⟨hne, hmin_le, hbdry_area, by linarith⟩

theorem qte_crofton_le_rt_mincut :
    (∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (hinj : Function.Injective N.bdry),
      tnContract N ≠ 0 →
      squareCroftonSup (tnContract N) ≤ rtCroftonBound N hinj ∧
      qte_regSquareCroftonPrice (tnContract N) ≤ rtCroftonBound N hinj ∧
      (∀ (L : Finset (Fin 4)) (A : Finset V), (∀ s, N.bdry s ∈ A ↔ s ∈ L) →
        rtMinCutArea N hinj L ≤ rtCutArea N A)) ∧
    (tnContract ame43Net = AME43 ∧
      squareCroftonSup (tnContract ame43Net) =
        rtCroftonBound ame43Net ame43Net_bdry_inj ∧
      qte_regSquareCroftonPrice (tnContract ame43Net) =
        rtCroftonBound ame43Net ame43Net_bdry_inj ∧
      rtCroftonBound ame43Net ame43Net_bdry_inj =
        2 * Real.sqrt 2 * (Real.log 3 / Real.log 2)) ∧
    (tnContract hbridgeNet ≠ 0 ∧
      rtMinCutArea hbridgeNet hbridgeNet_bdry_inj {0, 1} ≤ 1 ∧
      rtCutArea hbridgeNet (({0, 1} : Finset (Fin 4)).image hbridgeNet.bdry) = 2 ∧
      rtMinCutArea hbridgeNet hbridgeNet_bdry_inj {0, 1} <
        rtCutArea hbridgeNet (({0, 1} : Finset (Fin 4)).image hbridgeNet.bdry)) :=
  ⟨fun _ _ _ _ _ _ _ N hinj hne => c32_crofton_le_rt_universal N hinj hne,
   c32_rt_saturation_ame43, c32_rt_bulk_homology_gain⟩

lemma c33_matrix_whitening {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Matrix α β ℂ) (hB : B ≠ 0) :
    ∃ (M : Matrix α α ℂ), IsUnit M ∧
      0 < B.rank ∧
      ((M * B) * (M * B).conjTranspose) * (M * B) = M * B ∧
      ((M * B) * (M * B).conjTranspose) * ((M * B) * (M * B).conjTranspose) =
        (M * B) * (M * B).conjTranspose ∧
      (((M * B) * (M * B).conjTranspose).trace).re = (B.rank : ℝ) ∧
      ((M * B).conjTranspose * (M * B)) * ((M * B).conjTranspose * (M * B)) =
        (M * B).conjTranspose * (M * B) ∧
      (((M * B).conjTranspose * (M * B)).trace).re = (B.rank : ℝ) := by
  set G : Matrix α α ℂ := B * B.conjTranspose
  have hG : G.IsHermitian := by
    change (B * B.conjTranspose).conjTranspose = B * B.conjTranspose
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  set μ : α → ℝ := hG.eigenvalues
  set U : Matrix α α ℂ := (hG.eigenvectorUnitary : Matrix α α ℂ)
  have hU_left : U.conjTranspose * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hU_right : U * U.conjTranspose = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hspec : G = U * Matrix.diagonal (fun i => (μ i : ℂ)) * U.conjTranspose := by
    have h := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  set C : Matrix α β ℂ := U.conjTranspose * B
  have hCC : C * C.conjTranspose = Matrix.diagonal (fun i => (μ i : ℂ)) := by
    calc C * C.conjTranspose
        = U.conjTranspose * (B * B.conjTranspose) * U := by
            simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U.conjTranspose * (U * Matrix.diagonal (fun i => (μ i : ℂ)) * U.conjTranspose) * U := by
            rw [← hspec]
      _ = (U.conjTranspose * U) * Matrix.diagonal (fun i => (μ i : ℂ)) * (U.conjTranspose * U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (μ i : ℂ)) := by
            rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  have hμ_eq : ∀ i : α, μ i = ∑ j : β, ‖C i j‖ ^ 2 := by
    intro i
    have hdiag := congrArg (fun M : Matrix α α ℂ => (M i i).re) hCC
    rw [Matrix.diagonal_apply_eq, Complex.ofReal_re] at hdiag
    rw [← hdiag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hμ_nonneg : ∀ i : α, 0 ≤ μ i := fun i => by
    rw [hμ_eq i]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hC_zero : ∀ i : α, ¬ 0 < μ i → ∀ j : β, C i j = 0 := by
    intro i hi j
    have h0 : ∑ k : β, ‖C i k‖ ^ 2 = 0 := by
      have heq : μ i = 0 := le_antisymm (le_of_not_gt hi) (hμ_nonneg i)
      rw [← hμ_eq i, heq]
    have hsq : ‖C i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp h0 j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  set D : Matrix α α ℂ :=
    Matrix.diagonal (fun i => if 0 < μ i then (((Real.sqrt (μ i))⁻¹ : ℝ) : ℂ) else 1)
  set Dinv : Matrix α α ℂ :=
    Matrix.diagonal (fun i => if 0 < μ i then ((Real.sqrt (μ i) : ℝ) : ℂ) else 1)
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split_ifs with h
      · have hs : Real.sqrt (μ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
        norm_cast
        exact inv_mul_cancel₀ hs
      · ring
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split_ifs with h
      · have hs : Real.sqrt (μ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
        norm_cast
        exact mul_inv_cancel₀ hs
      · ring
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  set M : Matrix α α ℂ := D * U.conjTranspose
  set Minv : Matrix α α ℂ := U * Dinv
  have hMMinv : M * Minv = 1 := by
    calc M * Minv = D * (U.conjTranspose * U) * Dinv := by simp only [M, Minv, Matrix.mul_assoc]
      _ = 1 := by rw [hU_left, Matrix.mul_one, hDDinv]
  have hMinvM : Minv * M = 1 := by
    calc Minv * M = U * (Dinv * D) * U.conjTranspose := by simp only [M, Minv, Matrix.mul_assoc]
      _ = 1 := by rw [hDinvD, Matrix.mul_one, hU_right]
  have hM_unit : IsUnit M := ⟨⟨M, Minv, hMMinv, hMinvM⟩, rfl⟩
  have hD_ct : D.conjTranspose = D := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp only [RCLike.star_def, Complex.conj_ofReal, map_one]
    · simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij), star_zero]
  set Q : Matrix α α ℂ := (M * B) * (M * B).conjTranspose
  have hMB : M * B = D * C := by simp only [M, C, Matrix.mul_assoc]
  have hQ_eq : Q = Matrix.diagonal (fun i => if 0 < μ i then (1 : ℂ) else 0) := by
    have h1 : Q = D * (C * C.conjTranspose) * D.conjTranspose := by
      calc Q = (M * B) * (M * B).conjTranspose := rfl
        _ = (D * C) * (D * C).conjTranspose := by rw [hMB]
        _ = D * (C * C.conjTranspose) * D.conjTranspose := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, hCC, hD_ct, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    split_ifs with h
    · have hs : Real.sqrt (μ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
      have hsq : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (le_of_lt h)
      norm_cast
      field_simp [hs]
      linarith
    · have heq : μ i = 0 := le_antisymm (le_of_not_gt h) (hμ_nonneg i)
      rw [heq]; simp
  have hQB' : Q * (M * B) = M * B := by
    ext i j
    rw [hMB, hQ_eq, Matrix.diagonal_mul, Matrix.diagonal_mul]
    split_ifs with h
    · simp only [one_mul]
    · simp only [hC_zero i h j, mul_zero]
  have hQQ : Q * Q = Q := by
    rw [hQ_eq, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> ring
  have hPP : ((M * B).conjTranspose * (M * B)) * ((M * B).conjTranspose * (M * B)) =
      (M * B).conjTranspose * (M * B) := by
    calc ((M * B).conjTranspose * (M * B)) * ((M * B).conjTranspose * (M * B))
        = (M * B).conjTranspose * (Q * (M * B)) := by simp only [Q, Matrix.mul_assoc]
      _ = (M * B).conjTranspose * (M * B) := by rw [hQB']
  have htr_P : (((M * B).conjTranspose * (M * B)).trace).re = (Q.trace).re := by
    rw [Matrix.trace_mul_comm]
  have hB_eq : B = Minv * (Q * (M * B)) := by
    rw [hQB', ← Matrix.mul_assoc, hMinvM, Matrix.one_mul]
  have hrank_le1 : B.rank ≤ Q.rank := by
    calc B.rank = (Minv * (Q * (M * B))).rank := by rw [← hB_eq]
      _ ≤ (Q * (M * B)).rank := Matrix.rank_mul_le_right Minv (Q * (M * B))
      _ ≤ Q.rank := Matrix.rank_mul_le_left Q (M * B)
  have hrank_le2 : Q.rank ≤ B.rank := by
    have hQ2 : Q = M * (B * (M * B).conjTranspose) := by simp only [Q, Matrix.mul_assoc]
    calc Q.rank = (M * (B * (M * B).conjTranspose)).rank := by rw [← hQ2]
      _ ≤ (B * (M * B).conjTranspose).rank := Matrix.rank_mul_le_right M _
      _ ≤ B.rank := Matrix.rank_mul_le_left B _
  have hrank_eq : B.rank = Q.rank := le_antisymm hrank_le1 hrank_le2
  have hQ_rank : Q.rank = (Finset.univ.filter (fun i : α => 0 < μ i)).card := by
    rw [hQ_eq, Matrix.rank_diagonal, Fintype.card_subtype]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp [h]
  have htr_Q : (Q.trace).re = (B.rank : ℝ) := by
    rw [hrank_eq, hQ_rank, hQ_eq, Matrix.trace_diagonal, Complex.re_sum]
    have : ∑ i : α, (if 0 < μ i then (1 : ℂ) else 0).re =
        ∑ i : α, if 0 < μ i then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp only [Complex.one_re, Complex.zero_re]
    rw [this, Finset.sum_boole]
  have hrank_pos : 0 < B.rank := by
    by_contra h0
    have hr0 : B.rank = 0 := Nat.eq_zero_of_not_pos h0
    rw [hrank_eq, hQ_rank, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hr0
    apply hB
    ext i j
    have hC0 : C = 0 := by
      ext r c; exact hC_zero r (hr0 (Finset.mem_univ r)) c
    have hBU : B = U * C := by
      simp only [C, ← Matrix.mul_assoc, hU_right, Matrix.one_mul]
    rw [hBU, hC0, Matrix.mul_zero]
  exact ⟨M, hM_unit, hrank_pos, hQB', hQQ, htr_Q, hPP, htr_P.trans htr_Q⟩

lemma c33_cutEntropy_zero {dim : Fin 4 → ℕ} (L : Finset (Fin 4)) :
    cutEntropy (0 : Tensor 4 dim) L = 0 := by
  have hρ : reducedDensityMatrix (0 : Tensor 4 dim) L = Matrix.diagonal (fun _ => ((0 : ℝ) : ℂ)) := by
    ext a₁ a₂
    rw [c14_rdm_eq_unnorm_div]
    have hu : c14_unnormRDM (0 : Tensor 4 dim) L a₁ a₂ = 0 := by
      simp only [c14_unnormRDM, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rw [hu, zero_div]
    by_cases h : a₁ = a₂
    · subst h; simp only [Matrix.diagonal_apply_eq, Complex.ofReal_zero]
    · simp only [Matrix.diagonal_apply_ne _ h]
  rw [c28_cutEntropy_of_rdm_diagonal _ _ (fun _ => 0) hρ]
  simp only [zero_mul, zero_div, Finset.sum_const_zero, neg_zero]

lemma c33_tensorPow_ne_zero {dim : Fin 4 → ℕ} {X : Tensor 4 dim} (hX : X ≠ 0) (n : ℕ) :
    laminarTensorPow X n ≠ 0 := by
  induction n with
  | zero => exact hX
  | succ k ih => exact c23_tensorProd_ne_zero ih hX

lemma c33_weightedCutRankBound_tensorProd (w : Finset (Fin 4) → ℝ)
    {d₁ d₂ : Fin 4 → ℕ} {X : Tensor 4 d₁} {Y : Tensor 4 d₂} (hX : X ≠ 0) (hY : Y ≠ 0) :
    weightedCutRankBound w (tensorProd X Y) =
      weightedCutRankBound w X + weightedCutRankBound w Y := by
  simp only [weightedCutRankBound, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [c23_cutRank_tensorProd, Nat.cast_mul]
  have h1 : (cutRank X L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (c23_cutRank_pos hX L))
  have h2 : (cutRank Y L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (c23_cutRank_pos hY L))
  rw [Real.log_mul h1 h2]; ring

lemma c33_weightedCutRankBound_tensorPow (w : Finset (Fin 4) → ℝ)
    {dim : Fin 4 → ℕ} {X : Tensor 4 dim} (hX : X ≠ 0) (n : ℕ) :
    weightedCutRankBound w (laminarTensorPow X n) =
      (n + 1 : ℝ) * weightedCutRankBound w X := by
  induction n with
  | zero =>
    change weightedCutRankBound w X = ((0 : ℕ) + 1 : ℝ) * weightedCutRankBound w X
    simp only [Nat.cast_zero, zero_add, one_mul]
  | succ k ih =>
    change weightedCutRankBound w (tensorProd (laminarTensorPow X k) X) = _
    rw [c33_weightedCutRankBound_tensorProd w (c33_tensorPow_ne_zero hX k) hX, ih]
    push_cast; ring

lemma c33_weightedCutEntropy_le_rankBound (w : Finset (Fin 4) → ℝ) (hw : ∀ L, 0 ≤ w L)
    {dim : Fin 4 → ℕ} {X : Tensor 4 dim} (hX : X ≠ 0)
    (A : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ) :
    weightedCutEntropy w (localFilterAct A X) ≤ weightedCutRankBound w X := by
  refine Finset.sum_le_sum fun L _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hw L)
  by_cases hAX : localFilterAct A X = 0
  · rw [hAX, c33_cutEntropy_zero]
    have h1 : (1 : ℝ) ≤ (cutRank X L : ℝ) := by exact_mod_cast c23_cutRank_pos hX L
    exact div_nonneg (Real.log_nonneg h1) (le_of_lt c28_log2_pos)
  · calc cutEntropy (localFilterAct A X) L
        ≤ Real.log (cutRank (localFilterAct A X) L : ℝ) / Real.log 2 :=
            c24_cutEntropy_le_log_cutRank _ hAX L
      _ ≤ Real.log (cutRank X L : ℝ) / Real.log 2 := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt c28_log2_pos)
            refine Real.log_le_log ?_ ?_
            · exact_mod_cast c23_cutRank_pos hAX L
            · exact_mod_cast c23_cutRank_localFilterAct_le A X L

lemma c33_weightedCutPrice_le_rankBound (w : Finset (Fin 4) → ℝ) (hw : ∀ L, 0 ≤ w L)
    {dim : Fin 4 → ℕ} {X : Tensor 4 dim} (hX : X ≠ 0) :
    weightedCutSup w X ≤ weightedCutRankBound w X := by
  refine csSup_le ?_ ?_
  · refine ⟨weightedCutEntropy w (localFilterAct (fun _ => 1) X), fun _ => 1, ?_, rfl⟩
    intro s; exact isUnit_one
  · rintro _ ⟨A, _, rfl⟩
    exact c33_weightedCutEntropy_le_rankBound w hw hX A

lemma c33_weightedCutEntropy_le_price (w : Finset (Fin 4) → ℝ) (hw : ∀ L, 0 ≤ w L)
    {dim : Fin 4 → ℕ} {X : Tensor 4 dim} (hX : X ≠ 0)
    (A : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (hA : localInvertible A) :
    weightedCutEntropy w (localFilterAct A X) ≤ weightedCutSup w X := by
  refine le_csSup ?_ ⟨A, hA, rfl⟩
  refine ⟨weightedCutRankBound w X, ?_⟩
  rintro _ ⟨B, _, rfl⟩
  exact c33_weightedCutEntropy_le_rankBound w hw hX B

lemma c33_price_le_reg_le_rankBound (w : Finset (Fin 4) → ℝ) (hw : ∀ L, 0 ≤ w L)
    {dim : Fin 4 → ℕ} {X : Tensor 4 dim} (hX : X ≠ 0) :
    weightedCutSup w X ≤ regWeightedCutSup w X ∧
      regWeightedCutSup w X ≤ weightedCutRankBound w X := by
  have hbdd : BddAbove (Set.range fun n : ℕ => weightedCutSup w (laminarTensorPow X n) / (n + 1 : ℝ)) := by
    refine ⟨weightedCutRankBound w X, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    calc weightedCutSup w (laminarTensorPow X n)
        ≤ weightedCutRankBound w (laminarTensorPow X n) :=
            c33_weightedCutPrice_le_rankBound w hw (c33_tensorPow_ne_zero hX n)
      _ = (n + 1 : ℝ) * weightedCutRankBound w X := c33_weightedCutRankBound_tensorPow w hX n
      _ = weightedCutRankBound w X * (n + 1 : ℝ) := mul_comm _ _
  constructor
  · calc weightedCutSup w X
        = weightedCutSup w (laminarTensorPow X 0) / ((0 : ℕ) + 1 : ℝ) := by
            simp only [laminarTensorPow, Nat.cast_zero, zero_add, div_one]; rfl
      _ ≤ regWeightedCutSup w X := le_ciSup hbdd 0
  · refine ciSup_le fun n => ?_
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    calc weightedCutSup w (laminarTensorPow X n)
        ≤ weightedCutRankBound w (laminarTensorPow X n) :=
            c33_weightedCutPrice_le_rankBound w hw (c33_tensorPow_ne_zero hX n)
      _ = (n + 1 : ℝ) * weightedCutRankBound w X := c33_weightedCutRankBound_tensorPow w hX n
      _ = weightedCutRankBound w X * (n + 1 : ℝ) := mul_comm _ _

lemma c33_zero_gap_of_rank_tight (w : Finset (Fin 4) → ℝ) (hw : ∀ L, 0 ≤ w L)
    {dim : Fin 4 → ℕ} {X : Tensor 4 dim} (hX : X ≠ 0)
    (A : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (hA : localInvertible A)
    (hreach : weightedCutEntropy w (localFilterAct A X) = weightedCutRankBound w X) :
    weightedCutSup w X = weightedCutRankBound w X ∧
      regWeightedCutSup w X = weightedCutRankBound w X := by
  have hle1 : weightedCutRankBound w X ≤ weightedCutSup w X := by
    rw [← hreach]; exact c33_weightedCutEntropy_le_price w hw hX A hA
  have ⟨hle2, hle3⟩ := c33_price_le_reg_le_rankBound w hw hX
  exact ⟨le_antisymm (le_trans hle2 hle3) hle1, le_antisymm hle3 (le_trans hle1 hle2)⟩

lemma c33_herm_entropy_of_sq_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {r : ℕ} (_hr : 0 < r)
    (hsq : H * H = ((1 : ℂ) / (r : ℂ)) • H) (htr : (H.trace).re = 1) :
    -∑ i : ι, hH.eigenvalues i * Real.log (hH.eigenvalues i) / Real.log 2 =
      Real.log (r : ℝ) / Real.log 2 := by
  have heig : ∀ i : ι, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 / (r : ℝ) := by
    intro i
    set v : EuclideanSpace ℂ ι := hH.eigenvectorBasis i
    have hv_ne : v.ofLp ≠ 0 := by
      intro h0
      have h1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have hv0 : v = 0 := by ext j; exact congrFun h0 j
      rw [hv0, norm_zero] at h1
      norm_num at h1
    have hmul : H.mulVec v.ofLp = ((hH.eigenvalues i : ℝ) : ℂ) • v.ofLp :=
      hH.mulVec_eigenvectorBasis i
    have hmul2 : (H * H).mulVec v.ofLp =
        (((hH.eigenvalues i : ℝ) : ℂ) * ((hH.eigenvalues i : ℝ) : ℂ)) • v.ofLp := by
      rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, hmul, smul_smul]
    have hmul3 : (H * H).mulVec v.ofLp =
        (((1 : ℂ) / (r : ℂ)) * ((hH.eigenvalues i : ℝ) : ℂ)) • v.ofLp := by
      rw [hsq, Matrix.smul_mulVec, hmul, smul_smul]
    have heq : (((hH.eigenvalues i : ℝ) : ℂ) * ((hH.eigenvalues i : ℝ) : ℂ)) • v.ofLp =
        (((1 : ℂ) / (r : ℂ)) * ((hH.eigenvalues i : ℝ) : ℂ)) • v.ofLp :=
      hmul2.symm.trans hmul3
    have hsub : ((((hH.eigenvalues i : ℝ) : ℂ) * ((hH.eigenvalues i : ℝ) : ℂ)) -
        (((1 : ℂ) / (r : ℂ)) * ((hH.eigenvalues i : ℝ) : ℂ))) • v.ofLp = 0 := by
      rw [sub_smul, heq, sub_self]
    have hcoeff : (((hH.eigenvalues i : ℝ) : ℂ) * ((hH.eigenvalues i : ℝ) : ℂ)) -
        (((1 : ℂ) / (r : ℂ)) * ((hH.eigenvalues i : ℝ) : ℂ)) = 0 :=
      (smul_eq_zero.mp hsub).resolve_right hv_ne
    have hdiv : ((1 : ℂ) / (r : ℂ)).re = 1 / (r : ℝ) := by
      rw [show (1 : ℂ) / (r : ℂ) = (((1 : ℝ) / (r : ℝ) : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_re _
    have hre := congrArg Complex.re hcoeff
    rw [Complex.sub_re, Complex.mul_re, Complex.mul_re, hdiv] at hre
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, mul_zero, sub_zero] at hre
    have hre' : hH.eigenvalues i * (hH.eigenvalues i - 1 / (r : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hre' with h0 | h1
    · left; exact h0
    · right; linarith
  have hterm : ∀ i : ι,
      -(hH.eigenvalues i * Real.log (hH.eigenvalues i) / Real.log 2) =
        hH.eigenvalues i * (Real.log (r : ℝ) / Real.log 2) := by
    intro i
    rcases heig i with h0 | h1
    · rw [h0]; ring
    · rw [h1, one_div, Real.log_inv]; ring
  have hsum : -∑ i : ι, hH.eigenvalues i * Real.log (hH.eigenvalues i) / Real.log 2 =
      (∑ i : ι, hH.eigenvalues i) * (Real.log (r : ℝ) / Real.log 2) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have htr_eig : ∑ i : ι, hH.eigenvalues i = (H.trace).re := by
    have ht := hH.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re ht
    rw [Complex.re_sum] at hre
    have hcongr : ∑ i : ι, ((hH.eigenvalues i : ℝ) : ℂ).re = ∑ i : ι, hH.eigenvalues i :=
      Finset.sum_congr rfl fun i _ => Complex.ofReal_re (hH.eigenvalues i)
    exact hcongr.symm.trans hre.symm
  rw [hsum, htr_eig, htr, one_mul]

lemma c33_tensorProd_ne_zero {d₁ d₂ : Fin 4 → ℕ} {T : Tensor 4 d₁} {U : Tensor 4 d₂}
    (hT : T ≠ 0) (hU : U ≠ 0) : tensorProd T U ≠ 0 := by
  intro h0
  have h1 : 1 ≤ cutRank T Finset.univ := c23_cutRank_pos hT Finset.univ
  have h2 : 1 ≤ cutRank U Finset.univ := c23_cutRank_pos hU Finset.univ
  have h3 : cutRank (tensorProd T U) Finset.univ = 0 := by
    rw [h0]; simp only [cutRank, flattening]
    change (0 : Matrix _ _ ℂ).rank = 0
    exact Matrix.rank_zero
  rw [c23_cutRank_tensorProd] at h3
  nlinarith

def c33_combEquiv {dim : Fin 4 → ℕ} (L : Finset (Fin 4)) :
    (((s : ↥L) → Fin (dim s.1)) × ((s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1))) ≃
      ((s : Fin 4) → Fin (dim s)) where
  toFun p := combineIdx L p.1 p.2
  invFun idx := (fun s => idx s.1, fun s => idx s.1)
  left_inv p := by
    ext s
    · simp only [combineIdx, s.2, ↓reduceDIte]
    · simp only [combineIdx, s.2, ↓reduceDIte]
  right_inv idx := by
    funext s
    by_cases hs : s ∈ L
    · simp only [combineIdx, hs, ↓reduceDIte]
    · simp only [combineIdx, hs, ↓reduceDIte]

lemma c33_unnormRDM_eq_mul_conjTranspose {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (L : Finset (Fin 4)) :
    c14_unnormRDM T L = flattening T L * (flattening T L).conjTranspose := by
  ext a₁ a₂
  simp only [c14_unnormRDM, Matrix.mul_apply, Matrix.conjTranspose_apply, flattening]
  rfl

lemma c33_trace_unnormRDM_eq_tensorNormSq {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (L : Finset (Fin 4)) :
    ((c14_unnormRDM T L).trace).re = tensorNormSq T := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, c14_unnormRDM, RCLike.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (c33_combEquiv L) _ _ fun _ => rfl

lemma c33_cutEntropy_of_rdm_sq_eq_inv {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (L : Finset (Fin 4))
    {r : ℕ} (hr : 0 < r)
    (hsq : reducedDensityMatrix T L * reducedDensityMatrix T L =
      ((1 : ℂ) / (r : ℂ)) • reducedDensityMatrix T L)
    (htr : ((reducedDensityMatrix T L).trace).re = 1) :
    cutEntropy T L = Real.log (r : ℝ) / Real.log 2 := by
  exact c33_herm_entropy_of_sq_eq_inv (reducedDensityMatrix T L) _ hr hsq htr

lemma c33_cutEntropy_of_unnormRDM_idem {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (L : Finset (Fin 4))
    {r : ℕ} (hr : 0 < r)
    (hsq : c14_unnormRDM T L * c14_unnormRDM T L = c14_unnormRDM T L)
    (htr : ((c14_unnormRDM T L).trace).re = (r : ℝ)) :
    cutEntropy T L = Real.log (r : ℝ) / Real.log 2 := by
  have hnorm : tensorNormSq T = (r : ℝ) := by
    rw [← c33_trace_unnormRDM_eq_tensorNormSq T L, htr]
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hr)
  have hρ : reducedDensityMatrix T L = ((1 : ℂ) / (r : ℂ)) • c14_unnormRDM T L := by
    ext a₁ a₂
    rw [c14_rdm_eq_unnorm_div, hnorm, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hρ_sq : reducedDensityMatrix T L * reducedDensityMatrix T L =
      ((1 : ℂ) / (r : ℂ)) • reducedDensityMatrix T L := by
    rw [hρ, Matrix.smul_mul, Matrix.mul_smul, hsq]
  have hρ_tr : ((reducedDensityMatrix T L).trace).re = 1 := by
    rw [hρ, Matrix.trace_smul, smul_eq_mul]
    have hdiv : ((1 : ℂ) / (r : ℂ)) = (((1 : ℝ) / (r : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr]
    have hr_real : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hr)
    field_simp [hr_real]
  exact c33_cutEntropy_of_rdm_sq_eq_inv T L hr hρ_sq hρ_tr

def c33_singEquivGen {dim : Fin 4 → ℕ} (k : Fin 4) :
    Fin (dim k) ≃ ((s : ↥({k} : Finset (Fin 4))) → Fin (dim s.1)) where
  toFun x s := Fin.cast (congrArg dim (Finset.mem_singleton.mp s.2).symm) x
  invFun a := a ⟨k, Finset.mem_singleton_self k⟩
  left_inv x := by simp only [Fin.cast_refl, id_eq]
  right_inv a := by
    funext ⟨s, hs⟩
    have hsk : s = k := Finset.mem_singleton.mp hs
    subst hsk
    simp only [Fin.cast_refl, id_eq]

def c33_singleFilter {dim : Fin 4 → ℕ} (k : Fin 4)
    (M : Matrix (Fin (dim k)) (Fin (dim k)) ℂ) :
    (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ :=
  fun s => if h : s = k then M.submatrix (Fin.cast (congrArg dim h)) (Fin.cast (congrArg dim h)) else 1

lemma c33_singleFilter_invertible {dim : Fin 4 → ℕ} (k : Fin 4)
    (M : Matrix (Fin (dim k)) (Fin (dim k)) ℂ) (hM : IsUnit M) :
    localInvertible (c33_singleFilter k M) := by
  intro s
  simp only [c33_singleFilter]
  split_ifs with h
  · subst h
    have heq : M.submatrix (Fin.cast (congrArg dim rfl)) (Fin.cast (congrArg dim rfl)) = M := by
      ext i j; simp only [Matrix.submatrix_apply, Fin.cast_refl, id_eq]
    rw [heq]; exact hM
  · exact isUnit_one

lemma c33_cutEntropy_of_unnormRDM_sq_eq_smul {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (L : Finset (Fin 4))
    {r : ℕ} (hr : 0 < r) {c : ℝ} (hc : 0 < c)
    (hsq : c14_unnormRDM T L * c14_unnormRDM T L = (c : ℂ) • c14_unnormRDM T L)
    (htr : ((c14_unnormRDM T L).trace).re = c * (r : ℝ)) :
    cutEntropy T L = Real.log (r : ℝ) / Real.log 2 := by
  have hnorm : tensorNormSq T = c * (r : ℝ) := by
    rw [← c33_trace_unnormRDM_eq_tensorNormSq T L, htr]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hcr_ne : (c * (r : ℝ) : ℝ) ≠ 0 := ne_of_gt (mul_pos hc hr_pos)
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hr_c_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hr)
  have hρ : reducedDensityMatrix T L = ((1 : ℂ) / ((c : ℂ) * (r : ℂ))) • c14_unnormRDM T L := by
    ext a₁ a₂
    rw [c14_rdm_eq_unnorm_div, hnorm, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hρ_sq : reducedDensityMatrix T L * reducedDensityMatrix T L =
      ((1 : ℂ) / (r : ℂ)) • reducedDensityMatrix T L := by
    rw [hρ, Matrix.smul_mul, Matrix.mul_smul, hsq]
    simp only [smul_smul]
    congr 1
    field_simp [hc_ne, hr_c_ne] <;> ring
  have hρ_tr : ((reducedDensityMatrix T L).trace).re = 1 := by
    rw [hρ, Matrix.trace_smul, smul_eq_mul]
    have hdiv : ((1 : ℂ) / ((c : ℂ) * (r : ℂ))) = (((1 : ℝ) / (c * (r : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr]
    field_simp [hcr_ne]
  exact c33_herm_entropy_of_sq_eq_inv (reducedDensityMatrix T L) _ hr hρ_sq hρ_tr

def c33_fin4Equiv {dim : Fin 4 → ℕ} :
    ((s : Fin 4) → Fin (dim s)) ≃
      (Fin (dim 0) × Fin (dim 1) × Fin (dim 2) × Fin (dim 3)) where
  toFun idx := (idx 0, idx 1, idx 2, idx 3)
  invFun p s := match s with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2.1
    | ⟨3, _⟩ => p.2.2.2
  left_inv idx := by funext s; fin_cases s <;> rfl
  right_inv _ := rfl

def c33_filter02 {dim : Fin 4 → ℕ}
    (A0 : Matrix (Fin (dim 0)) (Fin (dim 0)) ℂ)
    (A2 : Matrix (Fin (dim 2)) (Fin (dim 2)) ℂ) :
    (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ
  | ⟨0, _⟩ => A0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => A2
  | ⟨3, _⟩ => 1

lemma c33_filter02_invertible {dim : Fin 4 → ℕ}
    {A0 : Matrix (Fin (dim 0)) (Fin (dim 0)) ℂ}
    {A2 : Matrix (Fin (dim 2)) (Fin (dim 2)) ℂ}
    (h0 : IsUnit A0) (h2 : IsUnit A2) :
    localInvertible (c33_filter02 A0 A2) := by
  intro s
  fin_cases s
  · exact h0
  · exact isUnit_one
  · exact h2
  · exact isUnit_one

lemma c33_bipartiteProd_ne_zero {dim : Fin 4 → ℕ}
    {M01 : Matrix (Fin (dim 0)) (Fin (dim 1)) ℂ}
    {M23 : Matrix (Fin (dim 2)) (Fin (dim 3)) ℂ}
    (h01 : M01 ≠ 0) (h23 : M23 ≠ 0) :
    bipartiteProd M01 M23 ≠ 0 := by
  intro h0
  have h1 : ∃ i j, M01 i j ≠ 0 := by
    by_contra hall; apply h01; ext i j; by_contra hne; exact hall ⟨i, j, hne⟩
  have h2 : ∃ k l, M23 k l ≠ 0 := by
    by_contra hall; apply h23; ext k l; by_contra hne; exact hall ⟨k, l, hne⟩
  rcases h1 with ⟨i, j, hij⟩
  rcases h2 with ⟨k, l, hkl⟩
  have hev := congrFun h0 (c33_fin4Equiv.symm (i, j, k, l))
  simp only [bipartiteProd, c33_fin4Equiv, Equiv.coe_fn_symm_mk, Pi.zero_apply] at hev
  exact mul_ne_zero hij hkl hev

lemma c33_localFilterAct_filter02_bipartiteProd {dim : Fin 4 → ℕ}
    (A0 : Matrix (Fin (dim 0)) (Fin (dim 0)) ℂ)
    (A2 : Matrix (Fin (dim 2)) (Fin (dim 2)) ℂ)
    (M01 : Matrix (Fin (dim 0)) (Fin (dim 1)) ℂ)
    (M23 : Matrix (Fin (dim 2)) (Fin (dim 3)) ℂ) :
    localFilterAct (c33_filter02 A0 A2) (bipartiteProd M01 M23) =
      bipartiteProd (A0 * M01) (A2 * M23) := by
  funext idx
  simp only [localFilterAct, bipartiteProd, Matrix.mul_apply]
  rw [← Fintype.sum_equiv c33_fin4Equiv.symm _ _ fun _ => rfl]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_four, c33_fin4Equiv, Equiv.coe_fn_symm_mk]
  change (∑ j0 : Fin (dim 0), ∑ j1 : Fin (dim 1), ∑ j2 : Fin (dim 2), ∑ j3 : Fin (dim 3),
      (A0 (idx 0) j0 * (1 : Matrix (Fin (dim 1)) (Fin (dim 1)) ℂ) (idx 1) j1 *
        A2 (idx 2) j2 * (1 : Matrix (Fin (dim 3)) (Fin (dim 3)) ℂ) (idx 3) j3) *
        (M01 j0 j1 * M23 j2 j3)) = _
  simp only [Matrix.one_apply]
  have h1 : ∀ j0 j1 j2,
      (∑ j3 : Fin (dim 3),
        (A0 (idx 0) j0 * (if idx 1 = j1 then 1 else 0) * A2 (idx 2) j2 * (if idx 3 = j3 then 1 else 0)) *
          (M01 j0 j1 * M23 j2 j3)) =
      (A0 (idx 0) j0 * (if idx 1 = j1 then 1 else 0) * A2 (idx 2) j2) *
        (M01 j0 j1 * M23 j2 (idx 3)) := by
    intro j0 j1 j2
    rw [Finset.sum_eq_single (idx 3)]
    · simp only [↓reduceIte, mul_one]
    · intro j3 _ hne; simp only [Ne.symm hne, ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [h1]
  have h2 : ∀ j0,
      (∑ j1 : Fin (dim 1), ∑ j2 : Fin (dim 2),
        (A0 (idx 0) j0 * (if idx 1 = j1 then 1 else 0) * A2 (idx 2) j2) *
          (M01 j0 j1 * M23 j2 (idx 3))) =
      ∑ j2 : Fin (dim 2), (A0 (idx 0) j0 * M01 j0 (idx 1)) * (A2 (idx 2) j2 * M23 j2 (idx 3)) := by
    intro j0
    rw [Finset.sum_eq_single (idx 1)]
    · refine Finset.sum_congr rfl fun j2 _ => ?_
      simp only [↓reduceIte, mul_one]; ring
    · intro j1 _ hne
      refine Finset.sum_eq_zero fun j2 _ => ?_
      simp only [Ne.symm hne, ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [h2]
  rw [Finset.sum_mul_sum]

lemma c34_isUnit_submatrix {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {M : Matrix β β ℂ} (hM : IsUnit M) : IsUnit (M.submatrix e e) := by
  rcases hM with ⟨u, rfl⟩
  rw [isUnit_iff_exists]
  refine ⟨(u.inv : Matrix β β ℂ).submatrix e e, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e (fun x => (u : Matrix β β ℂ) (e i) x * (u.inv : Matrix β β ℂ) x (e j))]
    have h := congr_fun (congr_fun u.val_inv (e i)) (e j)
    simpa only [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h
  · ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e (fun x => (u.inv : Matrix β β ℂ) (e i) x * (u : Matrix β β ℂ) x (e j))]
    have h := congr_fun (congr_fun u.inv_val (e i)) (e j)
    simpa only [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h

lemma c34_flattening_ne_zero {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) (L : Finset (Fin 4)) :
    flattening T L ≠ 0 := by
  intro h
  apply hT
  funext idx
  have h1 := congr_fun (congr_fun h (fun s => idx s.1)) (fun s => idx s.1)
  have hcomb : flattenIdx L (fun s : ↥L => idx s.1) (fun s : {s : Fin 4 // s ∉ L} => idx s.1) = idx := by
    funext s
    by_cases hs : s ∈ L <;> simp [flattenIdx, hs]
  simpa [flattening, hcomb] using h1

lemma c34_cutRank_pos {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) (L : Finset (Fin 4)) :
    0 < cutRank T L :=
  (c33_matrix_whitening (flattening T L) (c34_flattening_ne_zero hT L)).choose_spec.2.1

lemma c34_flattening_singleFilter {dim : Fin 4 → ℕ} (k : Fin 4)
    (A_R : Matrix ((s : ↥({k} : Finset (Fin 4))) → Fin (dim s.1))
                  ((s : ↥({k} : Finset (Fin 4))) → Fin (dim s.1)) ℂ)
    (T : Tensor 4 dim) :
    flattening (localFilterAct (c33_singleFilter k
      (A_R.submatrix (c33_singEquivGen k) (c33_singEquivGen k))) T) ({k} : Finset (Fin 4)) =
    A_R * flattening T ({k} : Finset (Fin 4)) := by
  let L : Finset (Fin 4) := {k}
  let M := A_R.submatrix (c33_singEquivGen k) (c33_singEquivGen k)
  ext a b
  change ∑ j : (s : Fin 4) → Fin (dim s),
      (∏ s : Fin 4, c33_singleFilter k M s (flattenIdx L a b s) (j s)) * T j =
    ∑ a' : (s : ↥L) → Fin (dim s.1), A_R a a' * T (flattenIdx L a' b)
  rw [← Equiv.sum_comp (c33_combEquiv L), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have hterm : ∀ b' : (s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1),
      (∏ s : Fin 4, c33_singleFilter k M s (flattenIdx L a b s)
        (c33_combEquiv L (a', b') s)) * T (c33_combEquiv L (a', b')) =
      if b' = b then A_R a a' * T (flattenIdx L a' b) else 0 := by
    intro b'
    by_cases hbb : b' = b
    · subst hbb
      simp only [↓reduceIte]
      have hceq : c33_combEquiv L (a', b') = flattenIdx L a' b' := by
        funext s
        by_cases hs : s ∈ L <;> simp [c33_combEquiv, combineIdx, flattenIdx, hs]
      rw [hceq]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have h1 : c33_singleFilter k M k (flattenIdx L a b' k) (flattenIdx L a' b' k) =
          A_R a a' := by
        have ha : c33_singEquivGen k (flattenIdx L a b' k) = a := by
          funext ⟨s, hs⟩
          have hsk : s = k := Finset.mem_singleton.mp hs
          subst hsk
          simp [c33_singEquivGen, flattenIdx, L]
        have ha' : c33_singEquivGen k (flattenIdx L a' b' k) = a' := by
          funext ⟨s, hs⟩
          have hsk : s = k := Finset.mem_singleton.mp hs
          subst hsk
          simp [c33_singEquivGen, flattenIdx, L]
        unfold c33_singleFilter
        split_ifs with h
        · simp only [M, Matrix.submatrix_apply]
          change A_R (c33_singEquivGen k (flattenIdx L a b' k))
            (c33_singEquivGen k (flattenIdx L a' b' k)) = A_R a a'
          rw [ha, ha']
        · exact absurd rfl h
      have h2 : ∏ s ∈ Finset.univ.erase k,
          c33_singleFilter k M s (flattenIdx L a b' s) (flattenIdx L a' b' s) = 1 := by
        apply Finset.prod_eq_one
        intro s hs
        have hsk : s ≠ k := (Finset.mem_erase.mp hs).1
        have hsnot : s ∉ L := by simpa [L] using hsk
        unfold c33_singleFilter
        rw [dite_eq_right_of_eq_false (eq_false hsk), Matrix.one_apply]
        simp only [flattenIdx, hsnot, ↓reduceDIte, ↓reduceIte]
      rw [h1, h2, mul_one]
    · simp only [hbb, ↓reduceIte]
      have hex : ∃ s : {s : Fin 4 // s ∉ L}, b s ≠ b' s := by
        by_contra hall
        apply hbb
        funext s
        by_contra hne
        exact hall ⟨s, Ne.symm hne⟩
      rcases hex with ⟨⟨s, hsnot⟩, hne⟩
      have hsk : s ≠ k := by simpa [L] using hsnot
      have hzero : ∏ t : Fin 4, c33_singleFilter k M t (flattenIdx L a b t)
          (c33_combEquiv L (a', b') t) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ s)
        have hceq : c33_combEquiv L (a', b') s = b' ⟨s, hsnot⟩ := by
          simp [c33_combEquiv, combineIdx, hsnot]
        unfold c33_singleFilter
        rw [dite_eq_right_of_eq_false (eq_false hsk), Matrix.one_apply]
        simp only [flattenIdx, hsnot, hceq, ↓reduceDIte, hne, ↓reduceIte]
      rw [hzero, zero_mul]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma c34_single_site_zero_gap {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (hT : T ≠ 0)
    (k : Fin 4) (c : ℝ) (hc : 0 ≤ c) :
    weightedCutSup (singleCutWeight k c) T =
      weightedCutRankBound (singleCutWeight k c) T ∧
    regWeightedCutSup (singleCutWeight k c) T =
      weightedCutRankBound (singleCutWeight k c) T := by
  have hw : ∀ L : Finset (Fin 4), 0 ≤ singleCutWeight k c L := by
    intro L; simp only [singleCutWeight]; split_ifs <;> linarith
  have hFne : flattening T ({k} : Finset (Fin 4)) ≠ 0 := c34_flattening_ne_zero hT {k}
  rcases c33_matrix_whitening (flattening T ({k} : Finset (Fin 4))) hFne with
    ⟨A_R, hAR_unit, hr_pos, _, hsq, htr, _, _⟩
  let M := A_R.submatrix (c33_singEquivGen k) (c33_singEquivGen k)
  have hA_inv : localInvertible (c33_singleFilter k M) :=
    c33_singleFilter_invertible k M (c34_isUnit_submatrix (c33_singEquivGen k) hAR_unit)
  have hrdm : c14_unnormRDM (localFilterAct (c33_singleFilter k M) T) ({k} : Finset (Fin 4)) =
      (A_R * flattening T {k}) * (A_R * flattening T {k}).conjTranspose := by
    rw [c33_unnormRDM_eq_mul_conjTranspose, c34_flattening_singleFilter k A_R T]
  have hcut : cutEntropy (localFilterAct (c33_singleFilter k M) T) ({k} : Finset (Fin 4)) =
      Real.log (cutRank T ({k} : Finset (Fin 4)) : ℝ) / Real.log 2 :=
    c33_cutEntropy_of_unnormRDM_idem _ _ hr_pos (by rw [hrdm]; exact hsq) (by rw [hrdm]; exact htr)
  have hreach : weightedCutEntropy (singleCutWeight k c)
        (localFilterAct (c33_singleFilter k M) T) =
      weightedCutRankBound (singleCutWeight k c) T := by
    simp only [weightedCutEntropy, weightedCutRankBound, singleCutWeight]
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases hL : L = {k}
    · simp only [hL, ↓reduceIte, hcut]
    · simp only [hL, ↓reduceIte, zero_mul]
  exact c33_zero_gap_of_rank_tight (singleCutWeight k c) hw hT
    (c33_singleFilter k M) hA_inv hreach

lemma c34_weightedCutEntropy_tensorProd (w : Finset (Fin 4) → ℝ)
    {d₁ d₂ : Fin 4 → ℕ} {T₁ : Tensor 4 d₁} {T₂ : Tensor 4 d₂}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) :
    weightedCutEntropy w (tensorProd T₁ T₂) =
      weightedCutEntropy w T₁ + weightedCutEntropy w T₂ := by
  simp only [weightedCutEntropy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [c5_cutEntropy_tensorProd hT₁ hT₂ L, mul_add]

lemma c34_weightedCutPrice_superadd (w : Finset (Fin 4) → ℝ) (hw : ∀ L, 0 ≤ w L)
    {d₁ d₂ : Fin 4 → ℕ} {T₁ : Tensor 4 d₁} {T₂ : Tensor 4 d₂}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) :
    weightedCutSup w T₁ + weightedCutSup w T₂ ≤
      weightedCutSup w (tensorProd T₁ T₂) := by
  have hne₁ : { v : ℝ | ∃ A, localInvertible A ∧
      v = weightedCutEntropy w (localFilterAct A T₁) }.Nonempty :=
    ⟨_, c33_filter02 1 1, c33_filter02_invertible isUnit_one isUnit_one, rfl⟩
  have hne₂ : { v : ℝ | ∃ A, localInvertible A ∧
      v = weightedCutEntropy w (localFilterAct A T₂) }.Nonempty :=
    ⟨_, c33_filter02 1 1, c33_filter02_invertible isUnit_one isUnit_one, rfl⟩
  have h1 : weightedCutSup w T₁ ≤
      weightedCutSup w (tensorProd T₁ T₂) - weightedCutSup w T₂ := by
    apply csSup_le hne₁
    rintro v₁ ⟨A₁, hA₁, rfl⟩
    have h2 : weightedCutSup w T₂ ≤
        weightedCutSup w (tensorProd T₁ T₂) -
          weightedCutEntropy w (localFilterAct A₁ T₁) := by
      apply csSup_le hne₂
      rintro v₂ ⟨A₂, hA₂, rfl⟩
      have hle := c33_weightedCutEntropy_le_price w hw (c33_tensorProd_ne_zero hT₁ hT₂)
        (c5_kronFilter A₁ A₂) (c5_kronFilter_invertible hA₁ hA₂)
      rw [c5_localFilterAct_kronFilter,
        c34_weightedCutEntropy_tensorProd w (c4_localFilterAct_ne_zero_of_inv hA₁ hT₁)
          (c4_localFilterAct_ne_zero_of_inv hA₂ hT₂)] at hle
      linarith
    linarith
  linarith

lemma c34_weightedCutPrice_add_of_rank_tight (w : Finset (Fin 4) → ℝ) (hw : ∀ L, 0 ≤ w L)
    {d₁ d₂ : Fin 4 → ℕ} {T₁ : Tensor 4 d₁} {T₂ : Tensor 4 d₂}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (h1 : weightedCutSup w T₁ = weightedCutRankBound w T₁)
    (h2 : weightedCutSup w T₂ = weightedCutRankBound w T₂) :
    weightedCutSup w (tensorProd T₁ T₂) =
      weightedCutSup w T₁ + weightedCutSup w T₂ := by
  have hlo := c34_weightedCutPrice_superadd w hw hT₁ hT₂
  have hhi := c33_weightedCutPrice_le_rankBound w hw (c33_tensorProd_ne_zero hT₁ hT₂)
  rw [c33_weightedCutRankBound_tensorProd w hT₁ hT₂] at hhi
  linarith

lemma c34_rank_le_of_factor {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (X : Matrix α δ ℂ) (P : Matrix α β ℂ) (M : Matrix β γ ℂ) (K : Matrix γ δ ℂ)
    (h : X = P * M * K) : X.rank ≤ M.rank := by
  rw [h]
  exact (Matrix.rank_mul_le_left (P * M) K).trans (Matrix.rank_mul_le_right P M)

lemma c34_trace_mul_conjTranspose_eq_coe {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) {r : ℝ} (h : ((B * B.conjTranspose).trace).re = r) :
    (B * B.conjTranspose).trace = (r : ℂ) := by
  apply Complex.ext
  · simpa using h
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.im_sum, Complex.ofReal_im]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]

lemma c34_cutEntropy_of_unnormRDM_equiv {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (L : Finset (Fin 4))
    {α : Type*} [Fintype α] [DecidableEq α]
    (e : ((s : ↥L) → Fin (dim s.1)) ≃ α)
    (G : Matrix α α ℂ) {r : ℕ} (hr : 0 < r) {c : ℝ} (hc : 0 < c)
    (hR : ∀ a a', c14_unnormRDM T L a a' = (c : ℂ) * G (e a) (e a'))
    (hsq : G * G = G) (htr : (G.trace).re = (r : ℝ)) :
    cutEntropy T L = Real.log (r : ℝ) / Real.log 2 := by
  apply c33_cutEntropy_of_unnormRDM_sq_eq_smul T L hr hc
  · ext a a'
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hR]
    have h1 : ∑ x, (c : ℂ) * G (e a) (e x) * ((c : ℂ) * G (e x) (e a')) =
        (c : ℂ) * ((c : ℂ) * ∑ x, G (e a) (e x) * G (e x) (e a')) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1, Equiv.sum_comp e (fun y => G (e a) y * G y (e a'))]
    have h2 := congr_fun (congr_fun hsq (e a)) (e a')
    simp only [Matrix.mul_apply] at h2
    rw [h2]
  · have htr1 : (c14_unnormRDM T L).trace = (c : ℂ) * G.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, hR, ← Finset.mul_sum]
      rw [Equiv.sum_comp e (fun y => G y y)]
    rw [htr1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr]

def c34_compl0Equiv {dim : Fin 4 → ℕ} :
    (Fin (dim 1) × Fin (dim 2) × Fin (dim 3)) ≃
      ((s : {s : Fin 4 // s ∉ ({0} : Finset (Fin 4))}) → Fin (dim s.1)) where
  toFun p s := match s with
    | ⟨0, hs⟩ => absurd (by decide) hs | ⟨1, _⟩ => p.1 | ⟨2, _⟩ => p.2.1 | ⟨3, _⟩ => p.2.2
  invFun f := (f ⟨1, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv f := by funext ⟨s, hs⟩; fin_cases s <;> first | exact absurd (by decide) hs | rfl

def c34_compl1Equiv {dim : Fin 4 → ℕ} :
    (Fin (dim 0) × Fin (dim 2) × Fin (dim 3)) ≃
      ((s : {s : Fin 4 // s ∉ ({1} : Finset (Fin 4))}) → Fin (dim s.1)) where
  toFun p s := match s with
    | ⟨0, _⟩ => p.1 | ⟨1, hs⟩ => absurd (by decide) hs | ⟨2, _⟩ => p.2.1 | ⟨3, _⟩ => p.2.2
  invFun f := (f ⟨0, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv f := by funext ⟨s, hs⟩; fin_cases s <;> first | exact absurd (by decide) hs | rfl

def c34_compl2Equiv {dim : Fin 4 → ℕ} :
    (Fin (dim 0) × Fin (dim 1) × Fin (dim 3)) ≃
      ((s : {s : Fin 4 // s ∉ ({2} : Finset (Fin 4))}) → Fin (dim s.1)) where
  toFun p s := match s with
    | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, hs⟩ => absurd (by decide) hs | ⟨3, _⟩ => p.2.2
  invFun f := (f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨3, by decide⟩)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv f := by funext ⟨s, hs⟩; fin_cases s <;> first | exact absurd (by decide) hs | rfl

def c34_compl3Equiv {dim : Fin 4 → ℕ} :
    (Fin (dim 0) × Fin (dim 1) × Fin (dim 2)) ≃
      ((s : {s : Fin 4 // s ∉ ({3} : Finset (Fin 4))}) → Fin (dim s.1)) where
  toFun p s := match s with
    | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2 | ⟨3, hs⟩ => absurd (by decide) hs
  invFun f := (f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv f := by funext ⟨s, hs⟩; fin_cases s <;> first | exact absurd (by decide) hs | rfl

def c34_pair01Equiv {dim : Fin 4 → ℕ} :
    (Fin (dim 0) × Fin (dim 1)) ≃
      ((s : ↥({0, 1} : Finset (Fin 4))) → Fin (dim s.1)) where
  toFun p s := match s with
    | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
    | ⟨2, hs⟩ => absurd hs (by decide) | ⟨3, hs⟩ => absurd hs (by decide)
  invFun f := (f ⟨0, by decide⟩, f ⟨1, by decide⟩)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv f := by funext ⟨s, hs⟩; fin_cases s <;> first | exact absurd hs (by decide) | rfl

def c34_compl01Equiv {dim : Fin 4 → ℕ} :
    (Fin (dim 2) × Fin (dim 3)) ≃
      ((s : {s : Fin 4 // s ∉ ({0, 1} : Finset (Fin 4))}) → Fin (dim s.1)) where
  toFun p s := match s with
    | ⟨0, hs⟩ => absurd (by decide) hs | ⟨1, hs⟩ => absurd (by decide) hs
    | ⟨2, _⟩ => p.1 | ⟨3, _⟩ => p.2
  invFun f := (f ⟨2, by decide⟩, f ⟨3, by decide⟩)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv f := by funext ⟨s, hs⟩; fin_cases s <;> first | exact absurd (by decide) hs | rfl

lemma c34_bipartiteProd_cutRank_le {dim : Fin 4 → ℕ}
    (M01 : Matrix (Fin (dim 0)) (Fin (dim 1)) ℂ)
    (M23 : Matrix (Fin (dim 2)) (Fin (dim 3)) ℂ) :
    cutRank (bipartiteProd M01 M23) ({0} : Finset (Fin 4)) ≤ M01.rank ∧
    cutRank (bipartiteProd M01 M23) ({1} : Finset (Fin 4)) ≤ M01.rank ∧
    cutRank (bipartiteProd M01 M23) ({2} : Finset (Fin 4)) ≤ M23.rank ∧
    cutRank (bipartiteProd M01 M23) ({3} : Finset (Fin 4)) ≤ M23.rank ∧
    cutRank (bipartiteProd M01 M23) ({0, 1} : Finset (Fin 4)) ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cutRank]
    have h0 : (0 : Fin 4) ∈ ({0} : Finset (Fin 4)) := by decide
    have h1 : (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
    have h2 : (2 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
    have h3 : (3 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
    let P : Matrix ((s : ↥({0} : Finset (Fin 4))) → Fin (dim s.1)) (Fin (dim 0)) ℂ :=
      fun a i => if a ⟨0, h0⟩ = i then 1 else 0
    let K : Matrix (Fin (dim 1)) ((s : {s : Fin 4 // s ∉ ({0} : Finset (Fin 4))}) → Fin (dim s.1)) ℂ :=
      fun j b => if b ⟨1, h1⟩ = j then M23 (b ⟨2, h2⟩) (b ⟨3, h3⟩) else 0
    apply c34_rank_le_of_factor _ P M01 K
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [flattening, bipartiteProd, flattenIdx, h0, h1, h2, h3, ↓reduceDIte,
      P, K, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_zero]
  · rw [cutRank, ← Matrix.rank_transpose M01]
    have h0 : (0 : Fin 4) ∉ ({1} : Finset (Fin 4)) := by decide
    have h1 : (1 : Fin 4) ∈ ({1} : Finset (Fin 4)) := by decide
    have h2 : (2 : Fin 4) ∉ ({1} : Finset (Fin 4)) := by decide
    have h3 : (3 : Fin 4) ∉ ({1} : Finset (Fin 4)) := by decide
    let P : Matrix ((s : ↥({1} : Finset (Fin 4))) → Fin (dim s.1)) (Fin (dim 1)) ℂ :=
      fun a j => if a ⟨1, h1⟩ = j then 1 else 0
    let K : Matrix (Fin (dim 0)) ((s : {s : Fin 4 // s ∉ ({1} : Finset (Fin 4))}) → Fin (dim s.1)) ℂ :=
      fun i b => if b ⟨0, h0⟩ = i then M23 (b ⟨2, h2⟩) (b ⟨3, h3⟩) else 0
    apply c34_rank_le_of_factor _ P M01.transpose K
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [flattening, bipartiteProd, flattenIdx, h0, h1, h2, h3, ↓reduceDIte,
      P, K, Matrix.transpose_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_ite, mul_zero]
  · rw [cutRank]
    have h0 : (0 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    have h1 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    have h2 : (2 : Fin 4) ∈ ({2} : Finset (Fin 4)) := by decide
    have h3 : (3 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    let P : Matrix ((s : ↥({2} : Finset (Fin 4))) → Fin (dim s.1)) (Fin (dim 2)) ℂ :=
      fun a i => if a ⟨2, h2⟩ = i then 1 else 0
    let K : Matrix (Fin (dim 3)) ((s : {s : Fin 4 // s ∉ ({2} : Finset (Fin 4))}) → Fin (dim s.1)) ℂ :=
      fun j b => if b ⟨3, h3⟩ = j then M01 (b ⟨0, h0⟩) (b ⟨1, h1⟩) else 0
    apply c34_rank_le_of_factor _ P M23 K
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [flattening, bipartiteProd, flattenIdx, h0, h1, h2, h3, ↓reduceDIte,
      P, K, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_zero]
    exact mul_comm _ _
  · rw [cutRank, ← Matrix.rank_transpose M23]
    have h0 : (0 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
    have h1 : (1 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
    have h2 : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
    have h3 : (3 : Fin 4) ∈ ({3} : Finset (Fin 4)) := by decide
    let P : Matrix ((s : ↥({3} : Finset (Fin 4))) → Fin (dim s.1)) (Fin (dim 3)) ℂ :=
      fun a j => if a ⟨3, h3⟩ = j then 1 else 0
    let K : Matrix (Fin (dim 2)) ((s : {s : Fin 4 // s ∉ ({3} : Finset (Fin 4))}) → Fin (dim s.1)) ℂ :=
      fun i b => if b ⟨2, h2⟩ = i then M01 (b ⟨0, h0⟩) (b ⟨1, h1⟩) else 0
    apply c34_rank_le_of_factor _ P M23.transpose K
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [flattening, bipartiteProd, flattenIdx, h0, h1, h2, h3, ↓reduceDIte,
      P, K, Matrix.transpose_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_ite, mul_zero]
    exact mul_comm _ _
  · have h0 : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
    have h1 : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
    have h2 : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
    have h3 : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
    let U : Matrix ((s : ↥({0, 1} : Finset (Fin 4))) → Fin (dim s.1)) (Fin 1) ℂ :=
      fun a _ => M01 (a ⟨0, h0⟩) (a ⟨1, h1⟩)
    let V : Matrix (Fin 1) ((s : {s : Fin 4 // s ∉ ({0, 1} : Finset (Fin 4))}) → Fin (dim s.1)) ℂ :=
      fun _ b => M23 (b ⟨2, h2⟩) (b ⟨3, h3⟩)
    have hfac : flattening (bipartiteProd M01 M23) ({0, 1} : Finset (Fin 4)) = U * V := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [flattening, bipartiteProd, flattenIdx, h0, h1, h2, h3, ↓reduceDIte,
        U, V, Fin.sum_univ_one]
    calc cutRank (bipartiteProd M01 M23) ({0, 1} : Finset (Fin 4))
        = (U * V).rank := by rw [cutRank, hfac]
      _ = (U * (1 : Matrix (Fin 1) (Fin 1) ℂ) * V).rank := by rw [Matrix.mul_one]
      _ ≤ (1 : Matrix (Fin 1) (Fin 1) ℂ).rank :=
          c34_rank_le_of_factor _ U (1 : Matrix (Fin 1) (Fin 1) ℂ) V rfl
      _ ≤ 1 := Matrix.rank_le_width (1 : Matrix (Fin 1) (Fin 1) ℂ)

lemma c34_bipartiteProd_whitened_entropies {dim : Fin 4 → ℕ}
    (B01 : Matrix (Fin (dim 0)) (Fin (dim 1)) ℂ)
    (B23 : Matrix (Fin (dim 2)) (Fin (dim 3)) ℂ)
    {r01 r23 : ℕ} (hr01 : 0 < r01) (hr23 : 0 < r23)
    (h01_sq : (B01 * B01.conjTranspose) * (B01 * B01.conjTranspose) = B01 * B01.conjTranspose)
    (h01_tr : ((B01 * B01.conjTranspose).trace).re = (r01 : ℝ))
    (h01_rsq : (B01.conjTranspose * B01) * (B01.conjTranspose * B01) = B01.conjTranspose * B01)
    (h01_rtr : ((B01.conjTranspose * B01).trace).re = (r01 : ℝ))
    (h23_sq : (B23 * B23.conjTranspose) * (B23 * B23.conjTranspose) = B23 * B23.conjTranspose)
    (h23_tr : ((B23 * B23.conjTranspose).trace).re = (r23 : ℝ))
    (h23_rsq : (B23.conjTranspose * B23) * (B23.conjTranspose * B23) = B23.conjTranspose * B23)
    (h23_rtr : ((B23.conjTranspose * B23).trace).re = (r23 : ℝ)) :
    cutEntropy (bipartiteProd B01 B23) ({0} : Finset (Fin 4)) = Real.log (r01 : ℝ) / Real.log 2 ∧
    cutEntropy (bipartiteProd B01 B23) ({1} : Finset (Fin 4)) = Real.log (r01 : ℝ) / Real.log 2 ∧
    cutEntropy (bipartiteProd B01 B23) ({2} : Finset (Fin 4)) = Real.log (r23 : ℝ) / Real.log 2 ∧
    cutEntropy (bipartiteProd B01 B23) ({3} : Finset (Fin 4)) = Real.log (r23 : ℝ) / Real.log 2 ∧
    cutEntropy (bipartiteProd B01 B23) ({0, 1} : Finset (Fin 4)) =
      Real.log ((1 : ℕ) : ℝ) / Real.log 2 := by
  have ht01 : ∑ i : Fin (dim 0), ∑ j : Fin (dim 1), B01 i j * star (B01 i j) = ((r01 : ℝ) : ℂ) := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      c34_trace_mul_conjTranspose_eq_coe B01 h01_tr
  have ht23 : ∑ i : Fin (dim 2), ∑ j : Fin (dim 3), B23 i j * star (B23 i j) = ((r23 : ℝ) : ℂ) := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      c34_trace_mul_conjTranspose_eq_coe B23 h23_tr
  have hr01_pos : (0 : ℝ) < (r01 : ℝ) := Nat.cast_pos.mpr hr01
  have hr23_pos : (0 : ℝ) < (r23 : ℝ) := Nat.cast_pos.mpr hr23
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply c34_cutEntropy_of_unnormRDM_equiv _ _ (c33_singEquivGen 0).symm
      (B01 * B01.conjTranspose) hr01 hr23_pos _ h01_sq h01_tr
    intro a a'
    rw [c33_unnormRDM_eq_mul_conjTranspose, Matrix.mul_apply,
      ← Equiv.sum_comp c34_compl0Equiv, Fintype.sum_prod_type]
    have h0 : (0 : Fin 4) ∈ ({0} : Finset (Fin 4)) := by decide
    have h1 : (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
    have h2 : (2 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
    have h3 : (3 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
    simp only [Matrix.conjTranspose_apply, flattening, bipartiteProd,
      flattenIdx, h0, h1, h2, h3, ↓reduceDIte, c34_compl0Equiv,
      Equiv.coe_fn_mk, star_mul', c33_singEquivGen, Equiv.coe_fn_symm_mk]
    simp_rw [Fintype.sum_prod_type]
    calc ∑ j, ∑ i2, ∑ i3, B01 (a ⟨0, h0⟩) j * B23 i2 i3 * (star (B01 (a' ⟨0, h0⟩) j) * star (B23 i2 i3))
        = ∑ j, (B01 (a ⟨0, h0⟩) j * star (B01 (a' ⟨0, h0⟩) j)) *
            ∑ i2, ∑ i3, B23 i2 i3 * star (B23 i2 i3) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i2 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i3 _ => by ring
      _ = ((r23 : ℝ) : ℂ) * (B01 * B01.conjTranspose) (a ⟨0, h0⟩) (a' ⟨0, h0⟩) := by
          rw [ht23, ← Finset.sum_mul, mul_comm]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  · apply c34_cutEntropy_of_unnormRDM_equiv _ _ (c33_singEquivGen 1).symm
      (B01.conjTranspose * B01).transpose hr01 hr23_pos _
      (by rw [← Matrix.transpose_mul, h01_rsq]) (by rw [Matrix.trace_transpose, h01_rtr])
    intro a a'
    rw [c33_unnormRDM_eq_mul_conjTranspose, Matrix.mul_apply,
      ← Equiv.sum_comp c34_compl1Equiv, Fintype.sum_prod_type]
    have h0 : (0 : Fin 4) ∉ ({1} : Finset (Fin 4)) := by decide
    have h1 : (1 : Fin 4) ∈ ({1} : Finset (Fin 4)) := by decide
    have h2 : (2 : Fin 4) ∉ ({1} : Finset (Fin 4)) := by decide
    have h3 : (3 : Fin 4) ∉ ({1} : Finset (Fin 4)) := by decide
    simp only [Matrix.conjTranspose_apply, flattening, bipartiteProd,
      flattenIdx, h0, h1, h2, h3, ↓reduceDIte, c34_compl1Equiv,
      Equiv.coe_fn_mk, star_mul', c33_singEquivGen, Equiv.coe_fn_symm_mk]
    simp_rw [Fintype.sum_prod_type]
    calc ∑ i, ∑ i2, ∑ i3, B01 i (a ⟨1, h1⟩) * B23 i2 i3 * (star (B01 i (a' ⟨1, h1⟩)) * star (B23 i2 i3))
        = ∑ i, (star (B01 i (a' ⟨1, h1⟩)) * B01 i (a ⟨1, h1⟩)) *
            ∑ i2, ∑ i3, B23 i2 i3 * star (B23 i2 i3) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i2 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i3 _ => by ring
      _ = ((r23 : ℝ) : ℂ) * (B01.conjTranspose * B01).transpose (a ⟨1, h1⟩) (a' ⟨1, h1⟩) := by
          rw [ht23, ← Finset.sum_mul, mul_comm]
          simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · apply c34_cutEntropy_of_unnormRDM_equiv _ _ (c33_singEquivGen 2).symm
      (B23 * B23.conjTranspose) hr23 hr01_pos _ h23_sq h23_tr
    intro a a'
    rw [c33_unnormRDM_eq_mul_conjTranspose, Matrix.mul_apply,
      ← Equiv.sum_comp c34_compl2Equiv, Fintype.sum_prod_type]
    have h0 : (0 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    have h1 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    have h2 : (2 : Fin 4) ∈ ({2} : Finset (Fin 4)) := by decide
    have h3 : (3 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    simp only [Matrix.conjTranspose_apply, flattening, bipartiteProd,
      flattenIdx, h0, h1, h2, h3, ↓reduceDIte, c34_compl2Equiv,
      Equiv.coe_fn_mk, star_mul', c33_singEquivGen, Equiv.coe_fn_symm_mk]
    simp_rw [Fintype.sum_prod_type]
    calc ∑ i0, ∑ i1, ∑ j, B01 i0 i1 * B23 (a ⟨2, h2⟩) j * (star (B01 i0 i1) * star (B23 (a' ⟨2, h2⟩) j))
        = (∑ i0, ∑ i1, B01 i0 i1 * star (B01 i0 i1)) *
            ∑ j, B23 (a ⟨2, h2⟩) j * star (B23 (a' ⟨2, h2⟩) j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i0 _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ((r01 : ℝ) : ℂ) * (B23 * B23.conjTranspose) (a ⟨2, h2⟩) (a' ⟨2, h2⟩) := by
          rw [ht01]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  · apply c34_cutEntropy_of_unnormRDM_equiv _ _ (c33_singEquivGen 3).symm
      (B23.conjTranspose * B23).transpose hr23 hr01_pos _
      (by rw [← Matrix.transpose_mul, h23_rsq]) (by rw [Matrix.trace_transpose, h23_rtr])
    intro a a'
    rw [c33_unnormRDM_eq_mul_conjTranspose, Matrix.mul_apply,
      ← Equiv.sum_comp c34_compl3Equiv, Fintype.sum_prod_type]
    have h0 : (0 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
    have h1 : (1 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
    have h2 : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
    have h3 : (3 : Fin 4) ∈ ({3} : Finset (Fin 4)) := by decide
    simp only [Matrix.conjTranspose_apply, flattening, bipartiteProd,
      flattenIdx, h0, h1, h2, h3, ↓reduceDIte, c34_compl3Equiv,
      Equiv.coe_fn_mk, star_mul', c33_singEquivGen, Equiv.coe_fn_symm_mk]
    simp_rw [Fintype.sum_prod_type]
    calc ∑ i0, ∑ i1, ∑ i, B01 i0 i1 * B23 i (a ⟨3, h3⟩) * (star (B01 i0 i1) * star (B23 i (a' ⟨3, h3⟩)))
        = (∑ i0, ∑ i1, B01 i0 i1 * star (B01 i0 i1)) *
            ∑ i, star (B23 i (a' ⟨3, h3⟩)) * B23 i (a ⟨3, h3⟩) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i0 _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ((r01 : ℝ) : ℂ) * (B23.conjTranspose * B23).transpose (a ⟨3, h3⟩) (a' ⟨3, h3⟩) := by
          rw [ht01]
          simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · let u : ((s : ↥({0, 1} : Finset (Fin 4))) → Fin (dim s.1)) → ℂ :=
      fun a => B01 (a ⟨0, by decide⟩) (a ⟨1, by decide⟩)
    have hR01 : ∀ a a', c14_unnormRDM (bipartiteProd B01 B23) ({0, 1} : Finset (Fin 4)) a a' =
        ((r23 : ℝ) : ℂ) * (u a * star (u a')) := by
      intro a a'
      rw [c33_unnormRDM_eq_mul_conjTranspose, Matrix.mul_apply,
        ← Equiv.sum_comp c34_compl01Equiv, Fintype.sum_prod_type]
      have h0 : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
      have h1 : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
      have h2 : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
      have h3 : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
      simp only [Matrix.conjTranspose_apply, flattening, bipartiteProd,
        flattenIdx, h0, h1, h2, h3, ↓reduceDIte, c34_compl01Equiv,
        Equiv.coe_fn_mk, star_mul']
      calc ∑ i2, ∑ i3, u a * B23 i2 i3 * (star (u a') * star (B23 i2 i3))
          = (u a * star (u a')) * ∑ i2, ∑ i3, B23 i2 i3 * star (B23 i2 i3) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i2 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i3 _ => by ring
        _ = ((r23 : ℝ) : ℂ) * (u a * star (u a')) := by rw [ht23, mul_comm]
    have hu_sum : ∑ x, u x * star (u x) = ((r01 : ℝ) : ℂ) := by
      rw [← Equiv.sum_comp c34_pair01Equiv, Fintype.sum_prod_type]
      simpa [u, c34_pair01Equiv] using ht01
    apply c33_cutEntropy_of_unnormRDM_sq_eq_smul _ _ Nat.one_pos (mul_pos hr01_pos hr23_pos)
    · ext a a'
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hR01, Complex.ofReal_mul]
      calc ∑ x, ((r23 : ℝ) : ℂ) * (u a * star (u x)) * (((r23 : ℝ) : ℂ) * (u x * star (u a')))
          = ((r23 : ℝ) : ℂ) * (∑ x, u x * star (u x)) * (((r23 : ℝ) : ℂ) * (u a * star (u a'))) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = ((r01 : ℝ) : ℂ) * ((r23 : ℝ) : ℂ) * (((r23 : ℝ) : ℂ) * (u a * star (u a'))) := by
            rw [hu_sum]; ring
    · have htr01 : (c14_unnormRDM (bipartiteProd B01 B23) ({0, 1} : Finset (Fin 4))).trace =
          ((r23 : ℝ) : ℂ) * ((r01 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, hR01, ← Finset.mul_sum, hu_sum]
      rw [htr01]
      simp [mul_comm]

lemma c34_bipartite_tree_zero_gap {dim : Fin 4 → ℕ}
    (M01 : Matrix (Fin (dim 0)) (Fin (dim 1)) ℂ)
    (M23 : Matrix (Fin (dim 2)) (Fin (dim 3)) ℂ)
    (h01 : M01 ≠ 0) (h23 : M23 ≠ 0)
    (w : Finset (Fin 4) → ℝ) (hw : ∀ L, 0 ≤ w L)
    (hsupp : ∀ L, L ∉ laminarTreeCuts → w L = 0) :
    weightedCutSup w (bipartiteProd M01 M23) =
      weightedCutRankBound w (bipartiteProd M01 M23) ∧
    regWeightedCutSup w (bipartiteProd M01 M23) =
      weightedCutRankBound w (bipartiteProd M01 M23) := by
  have hT : bipartiteProd M01 M23 ≠ 0 := c33_bipartiteProd_ne_zero h01 h23
  rcases c33_matrix_whitening M01 h01 with ⟨A0, hA0, hr01, _, h01_sq, h01_tr, h01_rsq, h01_rtr⟩
  rcases c33_matrix_whitening M23 h23 with ⟨A2, hA2, hr23, _, h23_sq, h23_tr, h23_rsq, h23_rtr⟩
  rcases c34_bipartiteProd_cutRank_le M01 M23 with ⟨hR0, hR1, hR2, hR3, hR01⟩
  rcases c34_bipartiteProd_whitened_entropies (A0 * M01) (A2 * M23) hr01 hr23
      h01_sq h01_tr h01_rsq h01_rtr h23_sq h23_tr h23_rsq h23_rtr with
    ⟨hE0, hE1, hE2, hE3, hE01⟩
  have hge : weightedCutRankBound w (bipartiteProd M01 M23) ≤
      weightedCutEntropy w (localFilterAct (c33_filter02 A0 A2) (bipartiteProd M01 M23)) := by
    rw [c33_localFilterAct_filter02_bipartiteProd]
    apply Finset.sum_le_sum
    intro L _
    by_cases hL : L ∈ laminarTreeCuts
    · apply mul_le_mul_of_nonneg_left _ (hw L)
      simp only [laminarTreeCuts, Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl
      · rw [hE0]; exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (c34_cutRank_pos hT _)) (Nat.cast_le.mpr hR0)) c28_log2_pos.le
      · rw [hE1]; exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (c34_cutRank_pos hT _)) (Nat.cast_le.mpr hR1)) c28_log2_pos.le
      · rw [hE2]; exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (c34_cutRank_pos hT _)) (Nat.cast_le.mpr hR2)) c28_log2_pos.le
      · rw [hE3]; exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (c34_cutRank_pos hT _)) (Nat.cast_le.mpr hR3)) c28_log2_pos.le
      · rw [hE01]; exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (c34_cutRank_pos hT _)) (Nat.cast_le.mpr hR01)) c28_log2_pos.le
    · simp only [hsupp L hL, zero_mul, le_refl]
  have hle := c33_weightedCutEntropy_le_rankBound w hw hT (c33_filter02 A0 A2)
  exact c33_zero_gap_of_rank_tight w hw hT (c33_filter02 A0 A2)
    (c33_filter02_invertible hA0 hA2) (le_antisymm hle hge)

theorem qte_laminar_zero_gap :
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dim T hT k c hc
    exact c34_single_site_zero_gap T hT k c hc
  · intro d₁ d₂ T₁ T₂ hT₁ hT₂ k c hc
    have hw : ∀ L : Finset (Fin 4), 0 ≤ singleCutWeight k c L := by
      intro L; simp only [singleCutWeight]; split_ifs <;> linarith
    exact c34_weightedCutPrice_add_of_rank_tight (singleCutWeight k c) hw hT₁ hT₂
      (c34_single_site_zero_gap T₁ hT₁ k c hc).1 (c34_single_site_zero_gap T₂ hT₂ k c hc).1
  · intro dim M01 M23 h01 h23 w hw hsupp
    exact c34_bipartite_tree_zero_gap M01 M23 h01 h23 w hw hsupp
  · intro d₁ d₂ M01 M23 N01 N23 hM01 hM23 hN01 hN23 w hw hsupp
    exact c34_weightedCutPrice_add_of_rank_tight w hw
      (c33_bipartiteProd_ne_zero hM01 hM23) (c33_bipartiteProd_ne_zero hN01 hN23)
      (c34_bipartite_tree_zero_gap M01 M23 hM01 hM23 w hw hsupp).1
      (c34_bipartite_tree_zero_gap N01 N23 hN01 hN23 w hw hsupp).1

lemma c35_shannon_le_bernoulli_quarter (n : ℕ) (p : (Fin n → Fin 2) → ℝ)
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) :
    -(∑ y, p y * Real.log (p y)) / Real.log 2 ≤
      (n : ℝ) * (2 - Real.log 3 / Real.log 2) +
        (∑ y, p y * ((Finset.univ.filter (fun j => y j = 1)).card : ℝ)) *
          (Real.log 3 / Real.log 2) := by
  let q : (Fin n → Fin 2) → ℝ := fun y =>
    ∏ j : Fin n, if y j = 1 then (1 : ℝ) / 4 else (3 : ℝ) / 4
  have hq_pos : ∀ y, 0 < q y := fun y =>
    Finset.prod_pos fun j _ => by split_ifs <;> norm_num
  have hq_sum : ∑ y : Fin n → Fin 2, q y = 1 := by
    have h := (Fintype.prod_sum (fun (_ : Fin n) (b : Fin 2) =>
      if b = 1 then (1 : ℝ) / 4 else (3 : ℝ) / 4)).symm
    exact h.trans (by
      refine Finset.prod_eq_one fun _ _ => ?_
      rw [Fin.sum_univ_two]
      norm_num)
  have hlog_q : ∀ y, Real.log (q y) =
      (n : ℝ) * (Real.log 3 - 2 * Real.log 2) -
        ((Finset.univ.filter (fun j => y j = 1)).card : ℝ) * Real.log 3 := by
    intro y
    rw [Real.log_prod (fun j _ => ne_of_gt (by split_ifs <;> norm_num))]
    have hterm : ∀ j : Fin n,
        Real.log (if y j = 1 then (1 : ℝ) / 4 else (3 : ℝ) / 4) =
          (Real.log 3 - 2 * Real.log 2) - (if y j = 1 then Real.log 3 else 0) := by
      intro j
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; norm_num
      split_ifs
      · rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, h4]; ring
      · rw [Real.log_div (by norm_num) (by norm_num), h4]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have hpt : ∀ y, -(p y * Real.log (p y)) + p y * Real.log (q y) ≤ q y - p y := by
    intro y
    rcases (hp0 y).eq_or_lt with hpy | hpy
    · rw [← hpy]; simp only [zero_mul, neg_zero, add_zero, sub_zero]; exact le_of_lt (hq_pos y)
    · have hle := Real.log_le_sub_one_of_pos (div_pos (hq_pos y) hpy)
      rw [Real.log_div (ne_of_gt (hq_pos y)) (ne_of_gt hpy)] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpy)
      have hcancel : p y * (q y / p y - 1) = q y - p y := by
        field_simp [ne_of_gt hpy]
      linarith
  have hsum : -(∑ y, p y * Real.log (p y)) + ∑ y, p y * Real.log (q y) ≤ 0 := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun y _ => hpt y
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib, hq_sum, hp1,
      sub_self] at h1
    exact h1
  have hsum_q : ∑ y, p y * Real.log (q y) =
      (n : ℝ) * (Real.log 3 - 2 * Real.log 2) -
        (∑ y, p y * ((Finset.univ.filter (fun j => y j = 1)).card : ℝ)) * Real.log 3 := by
    have h1 : ∀ y, p y * Real.log (q y) =
        p y * ((n : ℝ) * (Real.log 3 - 2 * Real.log 2)) -
          (p y * ((Finset.univ.filter (fun j => y j = 1)).card : ℝ)) * Real.log 3 := fun y => by
      rw [hlog_q y]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  have hlog2 : 0 < Real.log 2 := c28_log2_pos
  rw [div_le_iff₀ hlog2]
  have hrhs : ((n : ℝ) * (2 - Real.log 3 / Real.log 2) +
      (∑ y, p y * ((Finset.univ.filter (fun j => y j = 1)).card : ℝ)) *
        (Real.log 3 / Real.log 2)) * Real.log 2 =
      (n : ℝ) * (2 * Real.log 2 - Real.log 3) +
        (∑ y, p y * ((Finset.univ.filter (fun j => y j = 1)).card : ℝ)) * Real.log 3 := by
    field_simp [ne_of_gt hlog2]
  linarith

lemma c35_householder_col0 {N : ℕ} (v : Fin (N + 1) → ℂ) :
    ∃ H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
      H.conjTranspose = H ∧ H * H = 1 ∧
      ∀ i : Fin N, (H.mulVec v) i.succ = 0 := by
  let α : ℝ := Real.sqrt (∑ i : Fin (N + 1), ‖v i‖ ^ 2)
  have hsum_nn : 0 ≤ ∑ i : Fin (N + 1), ‖v i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hα_nn : 0 ≤ α := Real.sqrt_nonneg _
  have hα_sq : α ^ 2 = ∑ i : Fin (N + 1), ‖v i‖ ^ 2 := Real.sq_sqrt hsum_nn
  by_cases hα : α = 0
  · refine ⟨1, Matrix.conjTranspose_one, one_mul 1, fun i => ?_⟩
    rw [Matrix.one_mulVec]
    have h0 : ∑ k : Fin (N + 1), ‖v k‖ ^ 2 = 0 := by rw [← hα_sq, hα]; norm_num
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖v k‖)).mp h0
      i.succ (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα)
    let c : ℂ := if v 0 = 0 then (α : ℂ) else -((α : ℂ) * v 0 / (‖v 0‖ : ℂ))
    have hstar_mul : ∀ z : ℂ, star z * z = (‖z‖ : ℂ) ^ 2 := fun z => by
      rw [Complex.star_def, Complex.conj_mul']
    have hcv : star c * v 0 = -((α : ℂ) * (‖v 0‖ : ℂ)) := by
      dsimp only [c]
      split_ifs with hv0
      · simp only [hv0, mul_zero, norm_zero, Complex.ofReal_zero, neg_zero]
      · have hn0 : (‖v 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0)
        simp only [star_neg, star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hsq := hstar_mul (v 0)
        rw [Complex.star_def] at hsq
        field_simp [hn0]
        linear_combination -(α : ℂ) * hsq
    have hvc : star (v 0) * c = -((α : ℂ) * (‖v 0‖ : ℂ)) := by
      have h := congr_arg star hcv
      simp only [star_mul, star_star, star_neg] at h
      have ha : star (α : ℂ) = (α : ℂ) := Complex.conj_ofReal α
      have hn : star (‖v 0‖ : ℂ) = (‖v 0‖ : ℂ) := Complex.conj_ofReal ‖v 0‖
      rw [ha, hn, mul_comm (‖v 0‖ : ℂ) (α : ℂ)] at h
      exact h
    have hcc : star c * c = (α : ℂ) ^ 2 := by
      dsimp only [c]
      split_ifs with hv0
      · rw [Complex.star_def, Complex.conj_ofReal, sq]
      · have hn0 : (‖v 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0)
        simp only [star_neg, star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal, neg_mul,
          mul_neg, neg_neg]
        have hsq := hstar_mul (v 0)
        rw [Complex.star_def] at hsq
        field_simp [hn0]
        linear_combination (α : ℂ) ^ 2 * hsq
    let u : Fin (N + 1) → ℂ := fun i => v i - if i = 0 then c else 0
    have hv_sum : ∑ i : Fin (N + 1), star (v i) * v i = (α : ℂ) ^ 2 := by
      simp_rw [hstar_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sum, hα_sq]
    have hv_tail : ∑ i : Fin N, star (v i.succ) * v i.succ =
        (α : ℂ) ^ 2 - star (v 0) * v 0 := by
      rw [Fin.sum_univ_succ] at hv_sum
      linear_combination hv_sum
    let s : ℝ := 2 * (α ^ 2 + α * ‖v 0‖)
    have hs_pos : 0 < s := by
      have : 0 ≤ α * ‖v 0‖ := mul_nonneg hα_nn (norm_nonneg _)
      nlinarith
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    have hs_eq : (s : ℂ) = 2 * ((α : ℂ) ^ 2 + (α : ℂ) * (‖v 0‖ : ℂ)) := by
      dsimp only [s]; push_cast; rfl
    have huu : ∑ i : Fin (N + 1), star (u i) * u i = (s : ℂ) := by
      rw [Fin.sum_univ_succ]
      have h0 : u 0 = v 0 - c := by simp [u]
      have hsucc : ∀ i : Fin N, u i.succ = v i.succ := fun i => by
        simp [u, Fin.succ_ne_zero]
      simp_rw [h0, hsucc, hv_tail, star_sub]
      rw [hs_eq]
      linear_combination hcc - hcv - hvc
    have huv : ∑ i : Fin (N + 1), star (u i) * v i = (s : ℂ) / 2 := by
      rw [Fin.sum_univ_succ]
      have h0 : u 0 = v 0 - c := by simp [u]
      have hsucc : ∀ i : Fin N, u i.succ = v i.succ := fun i => by
        simp [u, Fin.succ_ne_zero]
      simp_rw [h0, hsucc, hv_tail, star_sub]
      rw [hs_eq]
      linear_combination -hcv
    let H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      Matrix.of fun i k => (if i = k then (1 : ℂ) else 0) - (2 / (s : ℂ)) * u i * star (u k)
    refine ⟨H, ?_, ?_, ?_⟩
    · ext i k
      simp only [H, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul,
        star_div₀, star_star]
      have h1 : star (if k = i then (1 : ℂ) else 0) = if i = k then (1 : ℂ) else 0 := by
        by_cases h : i = k
        · subst h; simp
        · simp [h, Ne.symm h]
      have h2 : star (2 : ℂ) = (2 : ℂ) := by rw [Complex.star_def, map_ofNat]
      have hs : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
      rw [h1, h2, hs]
      ring
    · ext i j
      simp only [H, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hterm : ∀ k : Fin (N + 1),
          ((if i = k then (1 : ℂ) else 0) - 2 / (s : ℂ) * u i * star (u k)) *
            ((if k = j then (1 : ℂ) else 0) - 2 / (s : ℂ) * u k * star (u j)) =
          (if i = k then 1 else 0) * (if k = j then 1 else 0)
            - (if i = k then 2 / (s : ℂ) * u k * star (u j) else 0)
            - (if k = j then 2 / (s : ℂ) * u i * star (u k) else 0)
            + (4 / ((s : ℂ) ^ 2)) * u i * star (u j) * (star (u k) * u k) := by
        intro k; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, huu]
      simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hdelta : (∑ k : Fin (N + 1), (if i = k then (1 : ℂ) else 0) *
          (if k = j then (1 : ℂ) else 0)) = if i = j then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [hki.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hdelta]
      have hss : 4 / (s : ℂ) ^ 2 * (s : ℂ) = 4 / (s : ℂ) := by
        calc 4 / (s : ℂ) ^ 2 * (s : ℂ)
            = 4 * (s : ℂ)⁻¹ * ((s : ℂ)⁻¹ * (s : ℂ)) := by rw [div_eq_mul_inv, sq, mul_inv]; ring
          _ = 4 * (s : ℂ)⁻¹ * 1 := by rw [inv_mul_cancel₀ hs_ne]
          _ = 4 / (s : ℂ) := by rw [mul_one, ← div_eq_mul_inv]
      have h4 : 4 / (s : ℂ) ^ 2 * u i * star (u j) * (s : ℂ) =
          (4 / (s : ℂ) ^ 2 * (s : ℂ)) * u i * star (u j) := by ring
      rw [h4, hss]; ring
    · intro i
      simp only [H, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hterm : ∀ k : Fin (N + 1),
          ((if i.succ = k then (1 : ℂ) else 0) - 2 / (s : ℂ) * u i.succ * star (u k)) * v k =
          (if i.succ = k then v k else 0) - (2 / (s : ℂ) * u i.succ) * (star (u k) * v k) := by
        intro k; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, huv]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hsucc : u i.succ = v i.succ := by simp [u, Fin.succ_ne_zero]
      rw [hsucc]
      have hmul : (2 / (s : ℂ) * v i.succ) * ((s : ℂ) / 2) = v i.succ := by
        have h2 : (2 : ℂ) ≠ 0 := by norm_num
        calc (2 / (s : ℂ) * v i.succ) * ((s : ℂ) / 2)
            = ((s : ℂ) / (s : ℂ)) * ((2 : ℂ) / 2) * v i.succ := by ring
          _ = 1 * 1 * v i.succ := by rw [div_self hs_ne, div_self h2]
          _ = v i.succ := by ring
      rw [hmul, sub_self]

lemma c35_qr_upper_tri_unitary :
    ∀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ),
      ∃ U : Matrix (Fin N) (Fin N) ℂ,
        U * U.conjTranspose = 1 ∧ U.conjTranspose * U = 1 ∧
        ∀ i j : Fin N, j < i → (U * A) i j = 0
  | 0, _ => ⟨1, by simp, by simp, fun i => Fin.elim0 i⟩
  | N + 1, A => by
    obtain ⟨H, hHh, hH2, hHcol⟩ := c35_householder_col0 (fun i => A i 0)
    let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := H * A
    have hBcol : ∀ i : Fin N, B i.succ 0 = 0 := fun i => by
      simpa only [B, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hHcol i
    let B' : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => B i.succ j.succ
    obtain ⟨U', hU'1, hU'2, hU'tri⟩ := c35_qr_upper_tri_unitary B'
    let Ublk : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases (1 : ℂ) (fun _ => 0) j)
          (fun i' => Fin.cases 0 (fun j' => U' i' j') j) i
    have hUblk1 : Ublk * Ublk.conjTranspose = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp [Ublk, Matrix.conjTranspose_apply]
        | succ j' => simp [Ublk, Matrix.conjTranspose_apply, (Fin.succ_ne_zero j').symm]
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp [Ublk, Matrix.conjTranspose_apply]
        | succ j' =>
          simp only [Ublk, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.cases_zero,
            Fin.cases_succ, star_zero, mul_zero, zero_add, Fin.succ_inj]
          have h := congr_fun (congr_fun hU'1 i') j'
          simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hUblk2 : Ublk.conjTranspose * Ublk = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp [Ublk, Matrix.conjTranspose_apply]
        | succ j' => simp [Ublk, Matrix.conjTranspose_apply, (Fin.succ_ne_zero j').symm]
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp [Ublk, Matrix.conjTranspose_apply]
        | succ j' =>
          simp only [Ublk, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.cases_zero,
            Fin.cases_succ, star_zero, mul_zero, zero_add, Fin.succ_inj]
          have h := congr_fun (congr_fun hU'2 i') j'
          simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    refine ⟨Ublk * H, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, hHh, Matrix.mul_assoc, ← Matrix.mul_assoc H H, hH2,
        Matrix.one_mul, hUblk1]
    · rw [Matrix.conjTranspose_mul, hHh, Matrix.mul_assoc, ← Matrix.mul_assoc Ublk.conjTranspose Ublk,
        hUblk2, Matrix.one_mul, hH2]
    · intro i j hji
      rw [Matrix.mul_assoc]
      change (Ublk * B) i j = 0
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      cases i using Fin.cases with
      | zero => exact absurd hji (not_lt_of_ge (Fin.zero_le j))
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Ublk, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add]
          exact Finset.sum_eq_zero fun k _ => by rw [hBcol k, mul_zero]
        | succ j' =>
          simp only [Ublk, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add]
          have hlt : j' < i' := Fin.succ_lt_succ_iff.mp hji
          have h := hU'tri i' j' hlt
          simpa only [B', Matrix.mul_apply, Matrix.of_apply] using h

def c35_wt {n : ℕ} (v : Fin n → Fin 2) : ℕ := ∑ j : Fin n, (v j).val

lemma c36_weight_monotone_qr {N : ℕ} (w : Fin N → ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    ∃ U : Matrix (Fin N) (Fin N) ℂ,
      U * U.conjTranspose = 1 ∧ U.conjTranspose * U = 1 ∧
      ∀ i j : Fin N, w j < w i → (U * A) i j = 0 := by
  let σ : Equiv.Perm (Fin N) := Tuple.sort w
  have hmono : Monotone (w ∘ σ) := Tuple.monotone_sort w
  obtain ⟨U', hU'1, hU'2, htri⟩ := c35_qr_upper_tri_unitary (Matrix.reindex σ.symm σ.symm A)
  refine ⟨Matrix.reindex σ σ U', ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin N, Matrix.reindex σ σ U' i k * (Matrix.reindex σ σ U').conjTranspose k j =
        (U' * U'.conjTranspose) (σ.symm i) (σ.symm j) := by
      rw [Matrix.mul_apply]
      refine Fintype.sum_equiv σ.symm _ _ (fun k => ?_)
      simp only [Matrix.reindex_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    rw [hsum, hU'1, Matrix.one_apply]
    simp only [Equiv.apply_eq_iff_eq]
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin N, (Matrix.reindex σ σ U').conjTranspose i k * Matrix.reindex σ σ U' k j =
        (U'.conjTranspose * U') (σ.symm i) (σ.symm j) := by
      rw [Matrix.mul_apply]
      refine Fintype.sum_equiv σ.symm _ _ (fun k => ?_)
      simp only [Matrix.reindex_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    rw [hsum, hU'2, Matrix.one_apply]
    simp only [Equiv.apply_eq_iff_eq]
  · intro i j hij
    have hlt : σ.symm j < σ.symm i := lt_of_not_ge fun hle => by
      have h1 := hmono hle
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      omega
    have hmul : (Matrix.reindex σ σ U' * A) i j =
        (U' * Matrix.reindex σ.symm σ.symm A) (σ.symm i) (σ.symm j) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv σ.symm _ _ (fun k => ?_)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
    rw [hmul]
    exact htri (σ.symm i) (σ.symm j) hlt

lemma c36_wt_eq_card {n : ℕ} (v : Fin n → Fin 2) :
    c35_wt v = (Finset.univ.filter (fun j => v j = 1)).card := by
  unfold c35_wt
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hlt := (v j).isLt
  by_cases h1 : v j = 1
  · simp [h1]
  · have hv0 : (v j).val = 0 := by
      have hne : (v j).val ≠ 1 := fun h => h1 (Fin.ext h)
      omega
    simp [h1, hv0]

lemma c36_wt_snoc {k : ℕ} (v : Fin k → Fin 2) (x : Fin 2) :
    c35_wt (Fin.snoc v x) = c35_wt v + x.val := by
  unfold c35_wt
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma c36_herm_entropy_le_diag_shannon {α : Type*} [Fintype α] [DecidableEq α]
    (H : Matrix α α ℂ) (hH : H.IsHermitian)
    (hpsd : ∀ i, 0 ≤ hH.eigenvalues i) :
    -(∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i)) / Real.log 2 ≤
      -(∑ a, (H a a).re * Real.log (H a a).re) / Real.log 2 := by
  let U : Matrix α α ℂ := hH.eigenvectorUnitary
  let D : α → α → ℝ := fun a i => ‖U a i‖ ^ 2
  have hU_mul : U * U.conjTranspose = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop)
  have hU_mul' : U.conjTranspose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop)
  have hD_nonneg : ∀ a i, 0 ≤ D a i := fun a i => sq_nonneg _
  have hD_row : ∀ a, ∑ i, D a i = 1 := by
    intro a
    have h1 := congrArg (fun M : Matrix α α ℂ => (M a a).re) hU_mul
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [D, Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq,
      Complex.mul_conj, Complex.ofReal_re]
  have hD_col : ∀ i, ∑ a, D a i = 1 := by
    intro i
    have h1 := congrArg (fun M : Matrix α α ℂ => (M i i).re) hU_mul'
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [D, Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq]
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hdiag : ∀ a, (H a a).re = ∑ i, D a i * hH.eigenvalues i := by
    intro a
    have hspec := congrArg (fun M : Matrix α α ℂ => (M a a).re) hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hspec
    rw [hspec, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hEntry : ((U * Matrix.diagonal (fun j : α => (hH.eigenvalues j : ℂ))) a i *
        (star U) i a).re = D a i * hH.eigenvalues i := by
      rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Complex.star_def]
      have h1 : U a i * (starRingEnd ℂ) (U a i) = (D a i : ℂ) := by
        simp only [D, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      have hmul : U a i * (hH.eigenvalues i : ℂ) * (starRingEnd ℂ) (U a i) =
          ((D a i * hH.eigenvalues i : ℝ) : ℂ) := by
        calc U a i * (hH.eigenvalues i : ℂ) * (starRingEnd ℂ) (U a i)
            = (U a i * (starRingEnd ℂ) (U a i)) * (hH.eigenvalues i : ℂ) := by ring
          _ = (D a i : ℂ) * (hH.eigenvalues i : ℂ) := by rw [h1]
          _ = ((D a i * hH.eigenvalues i : ℝ) : ℂ) := by push_cast; ring
      rw [hmul, Complex.ofReal_re]
    exact hEntry
  have hd_nonneg : ∀ a, 0 ≤ (H a a).re := by
    intro a
    rw [hdiag a]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hD_nonneg a i) (hpsd i))
  have hpt : ∀ a i,
      D a i * (hH.eigenvalues i * Real.log (H a a).re -
        hH.eigenvalues i * Real.log (hH.eigenvalues i)) ≤
      D a i * ((H a a).re - hH.eigenvalues i) := by
    intro a i
    by_cases hD0 : D a i = 0
    · simp [hD0]
    · by_cases hl0 : hH.eigenvalues i = 0
      · simp [hl0, mul_nonneg (hD_nonneg a i) (hd_nonneg a)]
      · have hDp : 0 < D a i := lt_of_le_of_ne (hD_nonneg a i) (Ne.symm hD0)
        have hlp : 0 < hH.eigenvalues i := lt_of_le_of_ne (hpsd i) (Ne.symm hl0)
        have hdp : 0 < (H a a).re := by
          rw [hdiag a]
          calc 0 < D a i * hH.eigenvalues i := mul_pos hDp hlp
            _ ≤ ∑ j, D a j * hH.eigenvalues j :=
              Finset.single_le_sum (fun j _ => mul_nonneg (hD_nonneg a j) (hpsd j))
                (Finset.mem_univ i)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hdp hlp)
        rw [Real.log_div hdp.ne' hlp.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hDp hlp).le
        have hR : D a i * hH.eigenvalues i * ((H a a).re / hH.eigenvalues i - 1) =
            D a i * ((H a a).re - hH.eigenvalues i) := by
          field_simp [hlp.ne']
        linarith
  have hsum_le : ∑ a, ∑ i, D a i * (hH.eigenvalues i * Real.log (H a a).re -
      hH.eigenvalues i * Real.log (hH.eigenvalues i)) ≤ 0 := by
    have hRHS_eq : ∑ a, ∑ i, D a i * ((H a a).re - hH.eigenvalues i) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hA : ∑ a, ∑ i, D a i * (H a a).re = ∑ a, (H a a).re := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.sum_mul, hD_row, one_mul]
      have hB : ∑ a, ∑ i, D a i * hH.eigenvalues i = ∑ i, hH.eigenvalues i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_mul, hD_col, one_mul]
      have htr : ∑ a, (H a a).re = ∑ i, hH.eigenvalues i := by
        simp_rw [hdiag]
        exact hB
      linarith
    calc ∑ a, ∑ i, D a i * (hH.eigenvalues i * Real.log (H a a).re -
          hH.eigenvalues i * Real.log (hH.eigenvalues i))
        ≤ ∑ a, ∑ i, D a i * ((H a a).re - hH.eigenvalues i) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun i _ => hpt a i))
      _ = 0 := hRHS_eq
  have hLHS : ∑ a, ∑ i, D a i * (hH.eigenvalues i * Real.log (H a a).re -
      hH.eigenvalues i * Real.log (hH.eigenvalues i)) =
      (∑ a, (H a a).re * Real.log (H a a).re) -
        ∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hdiag a, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_mul, hD_col, one_mul]
  rw [hLHS] at hsum_le
  exact div_le_div_of_nonneg_right (by linarith) c28_log2_pos.le

def c36_powEquiv : (k : ℕ) → (s : Fin 4) →
    Fin (powDim4 (fun _ => 2) k s) ≃ (Fin k → Fin 2)
  | 0, _ =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun i => Fin.ext (by
        have hi := i.isLt
        simp only [qte_powDim_zero] at hi
        change 0 = i.val
        omega)
      right_inv := fun v => funext (fun j => Fin.elim0 j) }
  | k + 1, s =>
    finProdFinEquiv.symm.trans
      (((c36_powEquiv k s).prodCongr (Equiv.refl (Fin 2))).trans
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun v => (Fin.init v, v (Fin.last k))
          left_inv := fun ⟨v, x⟩ => Prod.ext (by simp) (by simp)
          right_inv := fun v => Fin.snoc_init_self v })

lemma c36_w4_pow_support : ∀ (k : ℕ) (idx : (s : Fin 4) → Fin (powDim4 (fun _ => 2) k s)),
    tensorPow4 W4 k idx ≠ 0 →
      ∑ s : Fin 4, c35_wt (c36_powEquiv k s (idx s)) = k
  | 0, idx, _ => by
      simp [c35_wt]
  | k + 1, idx, hne => by
      change tensorProd (tensorPow4 W4 k) W4 idx ≠ 0 at hne
      unfold tensorProd at hne
      have h1 : tensorPow4 W4 k (fun s => (finProdFinEquiv.symm (idx s)).1) ≠ 0 :=
        left_ne_zero_of_mul hne
      have h2 : W4 (fun s => (finProdFinEquiv.symm (idx s)).2) ≠ 0 :=
        right_ne_zero_of_mul hne
      have ih := c36_w4_pow_support k (fun s => (finProdFinEquiv.symm (idx s)).1) h1
      have hw : ∑ s : Fin 4, ((finProdFinEquiv.symm (idx s)).2).val = 1 := by
        unfold W4 at h2
        rw [Fin.sum_univ_four]
        by_contra hne1
        exact h2 (ite_eq_right hne1)
      have hstep : ∀ s : Fin 4,
          c35_wt (c36_powEquiv (k + 1) s (idx s)) =
            c35_wt (c36_powEquiv k s (finProdFinEquiv.symm (idx s)).1) +
              ((finProdFinEquiv.symm (idx s)).2).val := by
        intro s
        exact c36_wt_snoc (c36_powEquiv k s (finProdFinEquiv.symm (idx s)).1)
          (finProdFinEquiv.symm (idx s)).2
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ih, hw]

lemma c36_w4_ne_zero : W4 ≠ 0 := by
  intro h
  have h0 := congrFun h ![1, 0, 0, 0]
  simp [W4] at h0

lemma c36_w4_pow_localFilter_support (k : ℕ)
    (M : (s : Fin 4) → Matrix (Fin (powDim4 (fun _ => 2) k s))
      (Fin (powDim4 (fun _ => 2) k s)) ℂ)
    (hM : ∀ s i j, c35_wt (c36_powEquiv k s j) < c35_wt (c36_powEquiv k s i) → M s i j = 0)
    (a : (s : Fin 4) → Fin (powDim4 (fun _ => 2) k s))
    (ha : localFilterAct M (tensorPow4 W4 k) a ≠ 0) :
    ∑ s : Fin 4, c35_wt (c36_powEquiv k s (a s)) ≤ k := by
  unfold localFilterAct at ha
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hbM : ∏ s : Fin 4, M s (a s) (b s) ≠ 0 := left_ne_zero_of_mul hb
  have hbT : tensorPow4 W4 k b ≠ 0 := right_ne_zero_of_mul hb
  have hsum_b := c36_w4_pow_support k b hbT
  calc ∑ s : Fin 4, c35_wt (c36_powEquiv k s (a s))
      ≤ ∑ s : Fin 4, c35_wt (c36_powEquiv k s (b s)) := by
        refine Finset.sum_le_sum (fun s _ => ?_)
        by_contra hlt
        exact hbM (Finset.prod_eq_zero (Finset.mem_univ s) (hM s (a s) (b s) (lt_of_not_ge hlt)))
    _ = k := hsum_b

lemma c36_w4_pow_shannon_sum_le (k : ℕ)
    (Y : Tensor 4 (powDim4 (fun _ => 2) k)) (hY : Y ≠ 0)
    (hsupp : ∀ a, Y a ≠ 0 → ∑ s : Fin 4, c35_wt (c36_powEquiv k s (a s)) ≤ k) :
    let p : Fin 4 → (Fin k → Fin 2) → ℝ := fun s v =>
      (∑ a : (t : Fin 4) → Fin (powDim4 (fun _ => 2) k t),
        if c36_powEquiv k s (a s) = v then ‖Y a‖ ^ 2 else 0) / tensorNormSq Y
    ∑ s : Fin 4, -(∑ v : Fin k → Fin 2, p s v * Real.log (p s v)) / Real.log 2 ≤
      (k : ℝ) * (4 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2))) := by
  intro p
  have hnorm_eq : tensorNormSq Y =
      ∑ a : (t : Fin 4) → Fin (powDim4 (fun _ => 2) k t), ‖Y a‖ ^ 2 := by
    unfold tensorNormSq
    first
    | rfl
    | (simp only [Complex.normSq_eq_norm_sq]; done)
    | (simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]; done)
    | (refine Finset.sum_congr rfl (fun a _ => ?_);
       rw [Complex.star_def, mul_comm, Complex.mul_conj,
         Complex.ofReal_re, Complex.normSq_eq_norm_sq])
    | (simp only [← sq]; done)
  have hnorm_pos : 0 < tensorNormSq Y := by
    rw [hnorm_eq]
    have hex : ∃ a, Y a ≠ 0 := by
      by_contra hall
      exact hY (funext (fun a => Classical.byContradiction (fun ha => hall ⟨a, ha⟩)))
    obtain ⟨a₀, ha₀⟩ := hex
    calc 0 < ‖Y a₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha₀)
      _ ≤ ∑ a, ‖Y a‖ ^ 2 :=
        Finset.single_le_sum (fun a _ => sq_nonneg ‖Y a‖) (Finset.mem_univ a₀)
  have hp0 : ∀ s v, 0 ≤ p s v := fun s v =>
    div_nonneg (Finset.sum_nonneg (fun a _ => by split_ifs <;> positivity)) hnorm_pos.le
  have hp1 : ∀ s, ∑ v : Fin k → Fin 2, p s v = 1 := by
    intro s
    simp only [p, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner : ∀ a : (t : Fin 4) → Fin (powDim4 (fun _ => 2) k t),
        (∑ v : Fin k → Fin 2, if c36_powEquiv k s (a s) = v then ‖Y a‖ ^ 2 else 0) =
          ‖Y a‖ ^ 2 := fun a => by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, ← hnorm_eq]
    exact div_self hnorm_pos.ne'
  have hwt_site : ∀ s : Fin 4,
      ∑ v : Fin k → Fin 2, p s v * ((Finset.univ.filter (fun j => v j = 1)).card : ℝ) =
        (∑ a, ‖Y a‖ ^ 2 * (c35_wt (c36_powEquiv k s (a s)) : ℝ)) / tensorNormSq Y := by
    intro s
    simp_rw [← c36_wt_eq_card]
    simp only [p, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hite : ∀ v : Fin k → Fin 2,
        (if c36_powEquiv k s (a s) = v then ‖Y a‖ ^ 2 else 0) * (c35_wt v : ℝ) =
          if c36_powEquiv k s (a s) = v then ‖Y a‖ ^ 2 * (c35_wt v : ℝ) else 0 := by
      intro v; split_ifs <;> ring
    simp_rw [hite]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hwt_sum :
      ∑ s : Fin 4, ∑ v : Fin k → Fin 2,
        p s v * ((Finset.univ.filter (fun j => v j = 1)).card : ℝ) ≤ (k : ℝ) := by
    simp_rw [hwt_site, ← Finset.sum_div]
    rw [div_le_iff₀ hnorm_pos, Finset.sum_comm]
    calc ∑ a, ∑ s : Fin 4, ‖Y a‖ ^ 2 * (c35_wt (c36_powEquiv k s (a s)) : ℝ)
        = ∑ a, ‖Y a‖ ^ 2 * (∑ s : Fin 4, (c35_wt (c36_powEquiv k s (a s)) : ℝ)) := by
          refine Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ a, ‖Y a‖ ^ 2 * (k : ℝ) := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          by_cases ha : Y a = 0
          · simp [ha]
          · have hle : (∑ s : Fin 4, (c35_wt (c36_powEquiv k s (a s)) : ℝ)) ≤ (k : ℝ) := by
              exact_mod_cast hsupp a ha
            exact mul_le_mul_of_nonneg_left hle (sq_nonneg ‖Y a‖)
      _ = (k : ℝ) * tensorNormSq Y := by
          rw [← Finset.sum_mul, ← hnorm_eq, mul_comm]
  have hbound : ∑ s : Fin 4, -(∑ v : Fin k → Fin 2, p s v * Real.log (p s v)) / Real.log 2 ≤
      ∑ s : Fin 4, ((k : ℝ) * (2 - Real.log 3 / Real.log 2) +
        (∑ v : Fin k → Fin 2, p s v * ((Finset.univ.filter (fun j => v j = 1)).card : ℝ)) *
          (Real.log 3 / Real.log 2)) :=
    Finset.sum_le_sum (fun s _ => c35_shannon_le_bernoulli_quarter k (p s) (hp0 s) (hp1 s))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.sum_mul] at hbound
  have hlog3_nonneg : 0 ≤ Real.log 3 / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by norm_num)) c28_log2_pos.le
  have hmul_le := mul_le_mul_of_nonneg_right hwt_sum hlog3_nonneg
  have halg : (4 : ℝ) * ((k : ℝ) * (2 - Real.log 3 / Real.log 2)) +
      (k : ℝ) * (Real.log 3 / Real.log 2) =
      (k : ℝ) * (4 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2))) := by ring
  linarith

def c37_kronMat {dim : Fin 4 → ℕ}
    (U : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (L : Finset (Fin 4)) :
    Matrix ((s : ↥L) → Fin (dim s.1)) ((s : ↥L) → Fin (dim s.1)) ℂ :=
  fun a b => ∏ s : ↥L, U s.1 (a s) (b s)

lemma c37_kronMat_mul_conjTranspose {dim : Fin 4 → ℕ}
    (U : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hU : ∀ s, U s * (U s).conjTranspose = 1) (L : Finset (Fin 4)) :
    c37_kronMat U L * (c37_kronMat U L).conjTranspose = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, c37_kronMat, star_prod,
    ← Finset.prod_mul_distrib, Matrix.one_apply]
  rw [← Fintype.prod_sum (fun (s : ↥L) (k : Fin (dim s.1)) =>
    U s.1 (a s) k * star (U s.1 (b s) k))]
  have hterm : ∀ s : ↥L,
      ∑ k : Fin (dim s.1), U s.1 (a s) k * star (U s.1 (b s) k) =
        if a s = b s then (1 : ℂ) else 0 := by
    intro s
    have h := congr_fun (congr_fun (hU s.1) (a s)) (b s)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp only [hterm]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
    obtain ⟨s, hs⟩ : ∃ s : ↥L, a s ≠ b s := not_forall.mp (fun h => hab (funext h))
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

lemma c37_kronMat_conjTranspose_mul {dim : Fin 4 → ℕ}
    (U : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hU : ∀ s, (U s).conjTranspose * U s = 1) (L : Finset (Fin 4)) :
    (c37_kronMat U L).conjTranspose * c37_kronMat U L = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, c37_kronMat, star_prod,
    ← Finset.prod_mul_distrib, Matrix.one_apply]
  rw [← Fintype.prod_sum (fun (s : ↥L) (k : Fin (dim s.1)) =>
    star (U s.1 k (a s)) * U s.1 k (b s))]
  have hterm : ∀ s : ↥L,
      ∑ k : Fin (dim s.1), star (U s.1 k (a s)) * U s.1 k (b s) =
        if a s = b s then (1 : ℂ) else 0 := by
    intro s
    have h := congr_fun (congr_fun (hU s.1) (a s)) (b s)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp only [hterm]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
    obtain ⟨s, hs⟩ : ∃ s : ↥L, a s ≠ b s := not_forall.mp (fun h => hab (funext h))
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

def c37_complMat {dim : Fin 4 → ℕ}
    (U : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (L : Finset (Fin 4)) :
    Matrix ((s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1))
           ((s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1)) ℂ :=
  fun d b => ∏ s : {s : Fin 4 // s ∉ L}, U s.1 (b s) (d s)

lemma c37_complMat_mul_conjTranspose {dim : Fin 4 → ℕ}
    (U : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hU : ∀ s, (U s).conjTranspose * U s = 1) (L : Finset (Fin 4)) :
    c37_complMat U L * (c37_complMat U L).conjTranspose = 1 := by
  ext d₁ d₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, c37_complMat, star_prod,
    ← Finset.prod_mul_distrib, Matrix.one_apply]
  rw [← Fintype.prod_sum (fun (s : {s : Fin 4 // s ∉ L}) (k : Fin (dim s.1)) =>
    U s.1 k (d₁ s) * star (U s.1 k (d₂ s)))]
  have hterm : ∀ s : {s : Fin 4 // s ∉ L},
      ∑ k : Fin (dim s.1), U s.1 k (d₁ s) * star (U s.1 k (d₂ s)) =
        if d₁ s = d₂ s then (1 : ℂ) else 0 := by
    intro s
    have h := congr_fun (congr_fun (hU s.1) (d₂ s)) (d₁ s)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    have hcomm : ∑ k : Fin (dim s.1), U s.1 k (d₁ s) * star (U s.1 k (d₂ s)) =
        ∑ k : Fin (dim s.1), star (U s.1 k (d₂ s)) * U s.1 k (d₁ s) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hcomm, h]
    by_cases he : d₁ s = d₂ s <;> simp [he, eq_comm]
  simp only [hterm]
  by_cases hd : d₁ = d₂
  · subst hd; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hd)]
    obtain ⟨s, hs⟩ : ∃ s : {s : Fin 4 // s ∉ L}, d₁ s ≠ d₂ s :=
      not_forall.mp (fun h => hd (funext h))
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

lemma c37_unnormRDM_localFilterAct_unitary {dim : Fin 4 → ℕ}
    (U : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hU : ∀ s, (U s).conjTranspose * U s = 1)
    (T : Tensor 4 dim) (L : Finset (Fin 4)) :
    c14_unnormRDM (localFilterAct U T) L =
      c37_kronMat U L * c14_unnormRDM T L * (c37_kronMat U L).conjTranspose := by
  let F : Tensor 4 dim →
      Matrix ((s : ↥L) → Fin (dim s.1)) ((s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1)) ℂ :=
    fun X a b => X (combineIdx L a b)
  have hRDM : ∀ X, c14_unnormRDM X L = F X * (F X).conjTranspose := by
    intro X; ext a₁ a₂; rw [Matrix.mul_apply]; rfl
  have hF : F (localFilterAct U T) = c37_kronMat U L * F T * c37_complMat U L := by
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    dsimp only [F, localFilterAct, c37_kronMat, c37_complMat]
    rw [← Equiv.sum_comp (c33_combEquiv L), Fintype.sum_prod_type]
    have hsplit : ∀ c d,
        ∏ s : Fin 4, U s (combineIdx L a b s) ((c33_combEquiv L (c, d)) s) =
          (∏ s : ↥L, U s.1 (a s) (c s)) * (∏ s : {s : Fin 4 // s ∉ L}, U s.1 (b s) (d s)) := by
      intro c d
      rw [← Finset.prod_mul_prod_compl L]
      congr 1
      · rw [← Finset.prod_coe_sort L]
        refine Finset.prod_congr rfl fun s _ => ?_
        have hs : s.1 ∈ L := s.2
        simp [c33_combEquiv, combineIdx, hs]
      · rw [← Finset.prod_coe_sort Lᶜ]
        refine Fintype.prod_equiv (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)) _ _ fun s => ?_
        have hs : s.1 ∉ L := Finset.mem_compl.mp s.2
        simp [c33_combEquiv, combineIdx, hs]
        rfl
    have hrew : ∀ c d,
        (∏ s : Fin 4, U s (combineIdx L a b s) ((c33_combEquiv L (c, d)) s)) *
            T (c33_combEquiv L (c, d)) =
          (∏ s : ↥L, U s.1 (a s) (c s)) * T (combineIdx L c d) *
            (∏ s : {s : Fin 4 // s ∉ L}, U s.1 (b s) (d s)) := by
      intro c d
      have hcomb : c33_combEquiv L (c, d) = combineIdx L c d := rfl
      rw [hsplit c d, hcomb]
      ring
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
  rw [hRDM (localFilterAct U T), hRDM T, hF, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    c37_kronMat U L * F T * c37_complMat U L *
        ((c37_complMat U L).conjTranspose * ((F T).conjTranspose * (c37_kronMat U L).conjTranspose))
      = c37_kronMat U L * F T * (c37_complMat U L * (c37_complMat U L).conjTranspose) *
          (F T).conjTranspose * (c37_kronMat U L).conjTranspose := by
          simp only [Matrix.mul_assoc]
    _ = c37_kronMat U L * (F T * (F T).conjTranspose) * (c37_kronMat U L).conjTranspose := by
          rw [c37_complMat_mul_conjTranspose U hU L, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

lemma c37_tensorNormSq_localFilterAct_unitary {dim : Fin 4 → ℕ}
    (U : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hU : ∀ s, (U s).conjTranspose * U s = 1) (T : Tensor 4 dim) :
    tensorNormSq (localFilterAct U T) = tensorNormSq T := by
  rw [← c33_trace_unnormRDM_eq_tensorNormSq (localFilterAct U T) ∅,
      ← c33_trace_unnormRDM_eq_tensorNormSq T ∅,
      c37_unnormRDM_localFilterAct_unitary U hU T ∅,
      Matrix.trace_mul_cycle,
      c37_kronMat_conjTranspose_mul U hU ∅, Matrix.one_mul]

lemma c37_reducedDensityMatrix_eq_smul {dim : Fin 4 → ℕ}
    (T : Tensor 4 dim) (L : Finset (Fin 4)) :
    reducedDensityMatrix T L = ((1 / tensorNormSq T : ℝ) : ℂ) • c14_unnormRDM T L := by
  ext a₁ a₂
  simp only [reducedDensityMatrix, normalizeTensor, c14_unnormRDM, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hr : 0 ≤ tensorNormSq T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [Complex.star_def]
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hr, Complex.ofReal_div, Complex.ofReal_one]
  simp only [div_eq_mul_inv]
  ring

lemma c37_herm_entropy_congr {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    -∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) / Real.log 2 =
    -∑ i, hB.eigenvalues i * Real.log (hB.eigenvalues i) / Real.log 2 := by
  subst hAB; rfl

lemma c37_cutEntropy_localFilterAct_unitary {dim : Fin 4 → ℕ}
    (U : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hU : ∀ s, U s * (U s).conjTranspose = 1 ∧ (U s).conjTranspose * U s = 1)
    (T : Tensor 4 dim) (L : Finset (Fin 4)) :
    cutEntropy (localFilterAct U T) L = cutEntropy T L := by
  let V := (c37_kronMat U L).conjTranspose
  have hU1 : ∀ s, U s * (U s).conjTranspose = 1 := fun s => (hU s).1
  have hU2 : ∀ s, (U s).conjTranspose * U s = 1 := fun s => (hU s).2
  have hV1 : V.conjTranspose * V = 1 := by
    simpa [V] using c37_kronMat_mul_conjTranspose U hU1 L
  have hV2 : V * V.conjTranspose = 1 := by
    simpa [V] using c37_kronMat_conjTranspose_mul U hU2 L
  have hEq : reducedDensityMatrix (localFilterAct U T) L =
      V.conjTranspose * reducedDensityMatrix T L * V := by
    rw [c37_reducedDensityMatrix_eq_smul, c37_reducedDensityMatrix_eq_smul,
        c37_tensorNormSq_localFilterAct_unitary U hU2 T,
        c37_unnormRDM_localFilterAct_unitary U hU2 T L]
    simp only [V, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul]
  rw [cutEntropy, cutEntropy,
      c37_herm_entropy_congr hEq (reducedDensityMatrix_isHermitian _ _)
        (c9_hermitian_conj_unitary_isHermitian (reducedDensityMatrix T L) V
          (reducedDensityMatrix_isHermitian T L))]
  exact c9_hermitian_entropy_conj_unitary (reducedDensityMatrix T L) V
    (reducedDensityMatrix_isHermitian T L) hV1 hV2

lemma c37_singleton_cutEntropy_le_shannon (k : ℕ)
    (Y : Tensor 4 (powDim4 (fun _ => 2) k)) (_hY : Y ≠ 0) (s : Fin 4) :
    cutEntropy Y {s} ≤
      -(∑ v : Fin k → Fin 2,
          ((∑ a, if c36_powEquiv k s (a s) = v then ‖Y a‖ ^ 2 else 0) / tensorNormSq Y) *
            Real.log ((∑ a, if c36_powEquiv k s (a s) = v then ‖Y a‖ ^ 2 else 0) / tensorNormSq Y)) /
        Real.log 2 := by
  have h1 := c36_herm_entropy_le_diag_shannon (reducedDensityMatrix Y {s})
    (reducedDensityMatrix_isHermitian Y {s})
    (c3_reducedDensityMatrix_eigenvalues_nonneg Y {s})
  have hcut : cutEntropy Y {s} =
      -(∑ i, (reducedDensityMatrix_isHermitian Y {s}).eigenvalues i *
        Real.log ((reducedDensityMatrix_isHermitian Y {s}).eigenvalues i)) / Real.log 2 := by
    rw [cutEntropy, ← Finset.sum_div, neg_div]
  rw [hcut]
  refine h1.trans_eq ?_
  congr 2
  let e1 : ((i : ({s} : Finset (Fin 4))) → Fin (powDim4 (fun _ => 2) k i.1)) ≃
      Fin (powDim4 (fun _ => 2) k s) :=
    { toFun := fun f => f ⟨s, Finset.mem_singleton_self s⟩
      invFun := fun x i => (Finset.mem_singleton.mp i.2).symm ▸ x
      left_inv := fun f => by
        ext i
        rcases i with ⟨j, hj⟩
        have hjs : j = s := Finset.mem_singleton.mp hj
        subst hjs; rfl
      right_inv := fun _ => rfl }
  let e := e1.trans (c36_powEquiv k s)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have hdiag : (reducedDensityMatrix Y {s} x x).re =
      (∑ a, if c36_powEquiv k s (a s) = e x then ‖Y a‖ ^ 2 else 0) / tensorNormSq Y := by
    rw [c37_reducedDensityMatrix_eq_smul, Matrix.smul_apply, smul_eq_mul,
        Complex.re_ofReal_mul, one_div, inv_mul_eq_div]
    congr 1
    have hre : (c14_unnormRDM Y {s} x x).re =
        ∑ b, ‖Y (combineIdx {s} x b)‖ ^ 2 := by
      simp only [c14_unnormRDM, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hre, ← Equiv.sum_comp (c33_combEquiv {s}), Fintype.sum_prod_type]
    have hcond : ∀ (x' : (i : ({s} : Finset (Fin 4))) → Fin (powDim4 (fun _ => 2) k i.1))
        (b : (i : {i : Fin 4 // i ∉ ({s} : Finset (Fin 4))}) → Fin (powDim4 (fun _ => 2) k i.1)),
        (c36_powEquiv k s ((c33_combEquiv {s} (x', b)) s) = e x) ↔ (x' = x) := by
      intro x' b
      have hval : (c33_combEquiv {s} (x', b)) s = e1 x' := by
        simp [c33_combEquiv, combineIdx, e1]
      rw [hval]
      exact e.injective.eq_iff
    have hsum : ∀ x',
        (∑ b, if c36_powEquiv k s ((c33_combEquiv {s} (x', b)) s) = e x then
          ‖Y (c33_combEquiv {s} (x', b))‖ ^ 2 else 0) =
        if x' = x then ∑ b, ‖Y (combineIdx {s} x' b)‖ ^ 2 else 0 := by
      intro x'
      simp_rw [hcond]
      by_cases hxx : x' = x
      · simp [hxx, c33_combEquiv]
      · simp [hxx]
    simp_rw [hsum]
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp
  rw [hdiag]

lemma c37_w4_pow_pair_cutRank_le :
    ∀ k : ℕ,
      cutRank (tensorPow4 W4 k) ({0, 1} : Finset (Fin 4)) ≤ 2 ^ k ∧
      cutRank (tensorPow4 W4 k) ({1, 2} : Finset (Fin 4)) ≤ 2 ^ k
  | 0 => by
      have hle : ∀ L : Finset (Fin 4),
          cutRank (tensorPow4 W4 0) L ≤ 1 := by
        intro L
        have hcard : Fintype.card ((s : ↥L) → Fin (powDim4 (fun _ => 2) 0 s.1)) = 1 := by
          rw [Fintype.card_eq_one_iff]
          refine ⟨fun _ => ⟨0, by simp [powDim4]⟩, fun f => funext fun s => Fin.ext ?_⟩
          have hlt : (f s).val < powDim4 (fun _ => 2) 0 s.1 := (f s).isLt
          have h1 : powDim4 (fun _ => 2) 0 s.1 = 1 := by simp [powDim4]
          omega
        calc cutRank (tensorPow4 W4 0) L
            ≤ Fintype.card ((s : ↥L) → Fin (powDim4 (fun _ => 2) 0 s.1)) :=
              Matrix.rank_le_card_height _
          _ = 1 := hcard
      exact ⟨hle _, hle _⟩
  | k + 1 => by
      obtain ⟨h01, h12⟩ := c37_w4_pow_pair_cutRank_le k
      obtain ⟨hw01, hw12⟩ := c28_w4_pair_cutRank_le
      constructor
      · change cutRank (tensorProd (tensorPow4 W4 k) W4) {0, 1} ≤ 2 ^ (k + 1)
        rw [c23_cutRank_tensorProd, pow_succ]
        exact Nat.mul_le_mul h01 hw01
      · change cutRank (tensorProd (tensorPow4 W4 k) W4) {1, 2} ≤ 2 ^ (k + 1)
        rw [c23_cutRank_tensorProd, pow_succ]
        exact Nat.mul_le_mul h12 hw12

lemma c37_w4_pow_price_le (k : ℕ) (_hk : 1 ≤ k) :
    squareCroftonSup (tensorPow4 W4 k) ≤
      (k : ℝ) * (4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2) := by
  have hw1 : 0 ≤ w1 := by
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    unfold w1; linarith
  have hw2 : 0 ≤ w2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    unfold w2; linarith
  have hB_nonneg : 0 ≤ 4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 := by
    have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
      have h : Real.log (3 : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
        Real.log_le_log (by norm_num) (by norm_num)
      simpa [Real.log_pow] using h
    have hdiv : Real.log 3 / Real.log 2 ≤ 2 :=
      (div_le_iff₀ c28_log2_pos).mpr (by linarith)
    nlinarith
  apply c29_squareCroftonPrice_le_of_bound
  intro A
  have hqr : ∀ s : Fin 4,
      ∃ U : Matrix (Fin (powDim4 (fun _ => 2) k s)) (Fin (powDim4 (fun _ => 2) k s)) ℂ,
        U * U.conjTranspose = 1 ∧ U.conjTranspose * U = 1 ∧
        ∀ i j, c35_wt (c36_powEquiv k s j) < c35_wt (c36_powEquiv k s i) → (U * A s) i j = 0 :=
    fun s => c36_weight_monotone_qr (fun i => c35_wt (c36_powEquiv k s i)) (A s)
  choose U hU1 hU2 hUtri using hqr
  let M := fun s => U s * A s
  let Y := localFilterAct M (tensorPow4 W4 k)
  have hYM : Y = localFilterAct U (localFilterAct A (tensorPow4 W4 k)) :=
    c28_localFilterAct_mul U A (tensorPow4 W4 k)
  have hcut_eq : ∀ L : Finset (Fin 4),
      cutEntropy (localFilterAct A (tensorPow4 W4 k)) L = cutEntropy Y L := by
    intro L
    rw [hYM, c37_cutEntropy_localFilterAct_unitary U (fun s => ⟨hU1 s, hU2 s⟩)]
  have hsc : squareCroftonEntropy (localFilterAct A (tensorPow4 W4 k)) =
      squareCroftonEntropy Y := by
    simp only [squareCroftonEntropy, hcut_eq]
  rw [hsc]
  by_cases hY : Y = 0
  · rw [hY, c29_squareCroftonEntropy_zero]
    exact mul_nonneg (Nat.cast_nonneg k) hB_nonneg
  · have hsupp : ∀ a, Y a ≠ 0 → ∑ s : Fin 4, c35_wt (c36_powEquiv k s (a s)) ≤ k :=
      c36_w4_pow_localFilter_support k M hUtri
    have hsing : cutEntropy Y {0} + cutEntropy Y {1} + cutEntropy Y {2} + cutEntropy Y {3} ≤
        (k : ℝ) * (4 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2))) := by
      have hsum4 : cutEntropy Y {0} + cutEntropy Y {1} + cutEntropy Y {2} + cutEntropy Y {3} =
          ∑ s : Fin 4, cutEntropy Y {s} := by
        rw [Fin.sum_univ_four]
      rw [hsum4]
      exact (Finset.sum_le_sum fun s _ => c37_singleton_cutEntropy_le_shannon k Y hY s).trans
        (c36_w4_pow_shannon_sum_le k Y hY hsupp)
    have hpair : ∀ L : Finset (Fin 4),
        cutRank (tensorPow4 W4 k) L ≤ 2 ^ k → cutEntropy Y L ≤ (k : ℝ) := by
      intro L hL
      have hrk : cutRank Y L ≤ 2 ^ k := (c23_cutRank_localFilterAct_le M _ L).trans hL
      refine (c24_cutEntropy_le_log_cutRank Y hY L).trans ?_
      by_cases h0 : cutRank Y L = 0
      · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]
        exact Nat.cast_nonneg k
      · have hpos : (0 : ℝ) < (cutRank Y L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hle : (cutRank Y L : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hrk
        have hlog : Real.log (cutRank Y L : ℝ) ≤ (k : ℝ) * Real.log 2 := by
          simpa [Real.log_pow] using Real.log_le_log hpos hle
        exact (div_le_iff₀ c28_log2_pos).mpr hlog
    have h01 : cutEntropy Y {0, 1} ≤ (k : ℝ) := hpair {0, 1} (c37_w4_pow_pair_cutRank_le k).1
    have h12 : cutEntropy Y {1, 2} ≤ (k : ℝ) := hpair {1, 2} (c37_w4_pow_pair_cutRank_le k).2
    have hdef : squareCroftonEntropy Y =
        w1 * (cutEntropy Y {0} + cutEntropy Y {1} + cutEntropy Y {2} + cutEntropy Y {3}) +
          w2 * (cutEntropy Y {0, 1} + cutEntropy Y {1, 2}) := rfl
    rw [hdef]
    nlinarith

theorem c37_w4_reg_exact :
    qte_regSquareCroftonPrice W4 =
      4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 := by
  have h_le : qte_regSquareCroftonPrice W4 ≤
      4 * w1 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2)) + 2 * w2 := by
    apply le_of_tendsto (qte_reg_exists c36_w4_ne_zero)
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    exact (div_le_iff₀ hkpos).mpr (by
      have h := c37_w4_pow_price_le k hk
      linarith)
  exact le_antisymm h_le qte_qit_benchmark_table.2.2.2.1.2.1

theorem c37_w4_reg_lt_two :
    qte_regSquareCroftonPrice W4 < 2 := by
  have hw1_pos : 0 < w1 := by
    have h2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    unfold w1; linarith
  have hlog : 4 * Real.log 2 < 3 * Real.log 3 := by
    have h : Real.log ((2 : ℝ) ^ (4 : ℕ)) < Real.log ((3 : ℝ) ^ (3 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h
  have hdiv : (4 : ℝ) / 3 < Real.log 3 / Real.log 2 :=
    (lt_div_iff₀ c28_log2_pos).mpr (by linarith)
  have hsum : 4 * w1 + 2 * w2 = 2 := by
    unfold w1 w2; ring
  rw [c37_w4_reg_exact]
  nlinarith

theorem c37_squareCroftonEntropy_localFilterAct_unitary {dim : Fin 4 → ℕ}
    (U : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hU : ∀ s, U s * (U s).conjTranspose = 1 ∧ (U s).conjTranspose * U s = 1)
    (T : Tensor 4 dim) :
    squareCroftonEntropy (localFilterAct U T) = squareCroftonEntropy T := by
  simp only [squareCroftonEntropy, c37_cutEntropy_localFilterAct_unitary U hU T]

theorem c37_w4_reg_pos : 0 < qte_regSquareCroftonPrice W4 := by
  have hw1_pos : 0 < w1 := by
    have h2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    unfold w1; linarith
  have hw2_nonneg : 0 ≤ w2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    unfold w2; linarith
  have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
    have h : Real.log (3 : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h
  have hdiv : Real.log 3 / Real.log 2 ≤ 2 :=
    (div_le_iff₀ c28_log2_pos).mpr (by linarith)
  rw [c37_w4_reg_exact]
  nlinarith

theorem c37_w4_reg_lt_diagonal2 :
    qte_regSquareCroftonPrice W4 < qte_regSquareCroftonPrice (diagonal 4 2) := by
  rw [qte_qit_benchmark_table.1.2]
  exact c37_w4_reg_lt_two

theorem c37_w4_reg_strict_hierarchy :
    0 < qte_regSquareCroftonPrice W4 ∧
    qte_regSquareCroftonPrice W4 < qte_regSquareCroftonPrice (diagonal 4 2) ∧
    qte_regSquareCroftonPrice (diagonal 4 2) < qte_regSquareCroftonPrice Bmix ∧
    qte_regSquareCroftonPrice (diagonal 4 2) < qte_regSquareCroftonPrice Cluster4 ∧
    qte_regSquareCroftonPrice Cluster4 < qte_regSquareCroftonPrice AME43 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlog : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hdiv : (1 : ℝ) < Real.log 3 / Real.log 2 :=
    (lt_div_iff₀ c28_log2_pos).mpr (by linarith)
  have hd2 := qte_qit_benchmark_table.1.2
  have hcl := qte_qit_benchmark_table.2.1.2
  have hame := qte_qit_benchmark_table.2.2.1.2
  have hbm := qte_qit_benchmark_table.2.2.2.2.2
  exact ⟨c37_w4_reg_pos, c37_w4_reg_lt_diagonal2, by linarith, by linarith, by nlinarith⟩

lemma c39_pow_le_add_one_imp_le_one (r : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → r ^ n ≤ (n : ℝ) + 1) : r ≤ 1 := by
  by_contra hr
  have hr1 : 1 < r := lt_of_not_ge hr
  set ε : ℝ := r - 1 with hε_def
  have hε : 0 < ε := by linarith
  set m : ℕ := Nat.ceil (4 / ε ^ 2) + 2 with hm_def
  have hm2 : 2 ≤ m := by omega
  have hm_real : 2 ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_eps : 4 ≤ (m : ℝ) * ε ^ 2 := by
    have h1 : 4 / ε ^ 2 ≤ (Nat.ceil (4 / ε ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / ε ^ 2) : ℝ) ≤ (m : ℝ) := by
      rw [hm_def]; push_cast; linarith
    have h3 : 4 / ε ^ 2 ≤ (m : ℝ) := le_trans h1 h2
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    rwa [div_le_iff₀ hε2] at h3
  have hpow : r ^ (2 * m) ≤ ((2 * m : ℕ) : ℝ) + 1 := h (2 * m) (by omega)
  have hr_eq : r = ε + 1 := by linarith
  have hterm : ε ^ 2 * (1 : ℝ) ^ (2 * m - 2) * ((2 * m).choose 2 : ℝ) ≤ (ε + 1) ^ (2 * m) := by
    rw [add_pow]
    refine Finset.single_le_sum (f := fun k => ε ^ k * (1 : ℝ) ^ (2 * m - k) * ((2 * m).choose k : ℝ))
      (fun k _ => by positivity) ?_
    exact Finset.mem_range.mpr (by omega)
  have hchoose : (2 * m).choose 2 = m * (2 * m - 1) := by
    rw [Nat.choose_two_right]
    have hmul : 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  have hchoose_real : ((2 * m).choose 2 : ℝ) = (m : ℝ) * (2 * (m : ℝ) - 1) := by
    rw [hchoose]
    have h2m : 1 ≤ 2 * m := by omega
    push_cast [Nat.cast_sub h2m]
    ring
  rw [one_pow, mul_one, hchoose_real, ← hr_eq] at hterm
  have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [h2m_cast] at hpow
  nlinarith [mul_le_mul_of_nonneg_right hm_eps (show (0 : ℝ) ≤ 2 * (m : ℝ) - 1 by linarith)]

lemma c39_sum_eq_sum_emb {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid M] (ι : α ↪ β) (f : β → M)
    (hf : ∀ y : β, (∀ x : α, ι x ≠ y) → f y = 0) :
    ∑ y : β, f y = ∑ x : α, f (ι x) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
  · rw [Finset.sum_image (fun a _ b _ h => ι.injective h)]
  · intro y _ hy
    apply hf
    intro x hx
    exact hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)

noncomputable def c39_embedTensor {d₁ d₂ : Fin 4 → ℕ}
    (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) (T : Tensor 4 d₁) : Tensor 4 d₂ :=
  fun idx =>
    if h : ∀ s : Fin 4, ∃ a : Fin (d₁ s), ι s a = idx s then
      T (fun s => Classical.choose (h s))
    else 0

lemma c39_embedTensor_apply_emb {d₁ d₂ : Fin 4 → ℕ}
    (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) (T : Tensor 4 d₁)
    (a : (s : Fin 4) → Fin (d₁ s)) :
    c39_embedTensor ι T (fun s => ι s (a s)) = T a := by
  unfold c39_embedTensor
  dsimp only
  split
  · next h =>
    congr 1
    funext s
    exact (ι s).injective (Classical.choose_spec (h s))
  · next h =>
    exact absurd (fun s => ⟨a s, rfl⟩) h

lemma c39_embedTensor_apply_neg {d₁ d₂ : Fin 4 → ℕ}
    (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) (T : Tensor 4 d₁)
    {idx : (s : Fin 4) → Fin (d₂ s)}
    (h : ¬ ∀ s : Fin 4, ∃ a : Fin (d₁ s), ι s a = idx s) :
    c39_embedTensor ι T idx = 0 := by
  unfold c39_embedTensor
  exact dif_neg h

lemma c39_embedTensor_ne_zero {d₁ d₂ : Fin 4 → ℕ}
    (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) {T : Tensor 4 d₁} (hT : T ≠ 0) :
    c39_embedTensor ι T ≠ 0 := by
  intro hzero
  apply hT
  funext a
  have h := congr_fun hzero (fun s => ι s (a s))
  rwa [c39_embedTensor_apply_emb] at h

noncomputable def c39_embedMatrix {m n : ℕ} (ι : Fin m ↪ Fin n)
    (M : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j =>
    if hi : ∃ a : Fin m, ι a = i then
      if hj : ∃ b : Fin m, ι b = j then
        M (Classical.choose hi) (Classical.choose hj)
      else 0
    else
      if i = j then 1 else 0

lemma c39_embedMatrix_one {m n : ℕ} (ι : Fin m ↪ Fin n) :
    c39_embedMatrix ι 1 = 1 := by
  ext i j
  unfold c39_embedMatrix
  split_ifs with hi hj hij
  · simp only [Matrix.one_apply]
    have hiff : Classical.choose hi = Classical.choose hj ↔ i = j := by
      constructor
      · intro h; rw [← Classical.choose_spec hi, ← Classical.choose_spec hj, h]
      · intro h; exact ι.injective (by rw [Classical.choose_spec hi, Classical.choose_spec hj, h])
    simp only [hiff]
  · simp only [Matrix.one_apply]
    have hne : i ≠ j := fun heq => hj (heq ▸ hi)
    simp only [hne, ite_false]
  · simp only [Matrix.one_apply, hij, ite_true]
  · simp only [Matrix.one_apply, hij, ite_false]

lemma c39_embedMatrix_apply_emb {m n : ℕ} (ι : Fin m ↪ Fin n)
    (M : Matrix (Fin m) (Fin m) ℂ) (a b : Fin m) :
    c39_embedMatrix ι M (ι a) (ι b) = M a b := by
  have ha : ∃ x : Fin m, ι x = ι a := ⟨a, rfl⟩
  have hb : ∃ y : Fin m, ι y = ι b := ⟨b, rfl⟩
  unfold c39_embedMatrix
  rw [dif_pos ha, dif_pos hb,
    ι.injective (Classical.choose_spec ha),
    ι.injective (Classical.choose_spec hb)]

lemma c39_embedMatrix_apply_emb_neg {m n : ℕ} (ι : Fin m ↪ Fin n)
    (M : Matrix (Fin m) (Fin m) ℂ) (a : Fin m) {j : Fin n} (hj : ¬ ∃ b : Fin m, ι b = j) :
    c39_embedMatrix ι M (ι a) j = 0 := by
  have ha : ∃ x : Fin m, ι x = ι a := ⟨a, rfl⟩
  unfold c39_embedMatrix
  rw [dif_pos ha, dif_neg hj]

lemma c39_embedMatrix_apply_neg {m n : ℕ} (ι : Fin m ↪ Fin n)
    (M : Matrix (Fin m) (Fin m) ℂ) {i : Fin n} (hi : ¬ ∃ a : Fin m, ι a = i) (j : Fin n) :
    c39_embedMatrix ι M i j = if i = j then 1 else 0 := by
  unfold c39_embedMatrix
  exact dif_neg hi

lemma c39_embedMatrix_mul {m n : ℕ} (ι : Fin m ↪ Fin n)
    (M N : Matrix (Fin m) (Fin m) ℂ) :
    c39_embedMatrix ι (M * N) = c39_embedMatrix ι M * c39_embedMatrix ι N := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : ∃ a : Fin m, ι a = i
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : ∃ b : Fin m, ι b = j
    · obtain ⟨b, rfl⟩ := hj
      rw [c39_embedMatrix_apply_emb, Matrix.mul_apply]
      rw [c39_sum_eq_sum_emb ι]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [c39_embedMatrix_apply_emb, c39_embedMatrix_apply_emb]
      · intro k hk
        have hnk : ¬ ∃ x : Fin m, ι x = k := fun ⟨x, hx⟩ => hk x hx
        rw [c39_embedMatrix_apply_emb_neg ι M a hnk, zero_mul]
    · rw [c39_embedMatrix_apply_emb_neg ι (M * N) a hj]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : ∃ c : Fin m, ι c = k
      · obtain ⟨c, rfl⟩ := hk
        rw [c39_embedMatrix_apply_emb_neg ι N c hj, mul_zero]
      · rw [c39_embedMatrix_apply_emb_neg ι M a hk, zero_mul]
  · rw [c39_embedMatrix_apply_neg ι (M * N) hi]
    symm
    rw [Finset.sum_eq_single i]
    · rw [c39_embedMatrix_apply_neg ι M hi, c39_embedMatrix_apply_neg ι N hi]
      split
      · rw [one_mul]
      · next h => exact absurd rfl h
    · intro k _ hki
      rw [c39_embedMatrix_apply_neg ι M hi]
      split
      · next h => exact absurd h.symm hki
      · rw [zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim

lemma c39_embedMatrix_isUnit {m n : ℕ} (ι : Fin m ↪ Fin n)
    {M : Matrix (Fin m) (Fin m) ℂ} (hM : IsUnit M) :
    IsUnit (c39_embedMatrix ι M) := by
  obtain ⟨u, rfl⟩ := hM
  refine ⟨⟨c39_embedMatrix ι u.val, c39_embedMatrix ι u.inv, ?_, ?_⟩, rfl⟩
  · rw [← c39_embedMatrix_mul, u.val_inv, c39_embedMatrix_one]
  · rw [← c39_embedMatrix_mul, u.inv_val, c39_embedMatrix_one]

lemma c39_localFilterAct_embed {d₁ d₂ : Fin 4 → ℕ}
    (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s))
    (A : (s : Fin 4) → Matrix (Fin (d₁ s)) (Fin (d₁ s)) ℂ)
    (T : Tensor 4 d₁) :
    localFilterAct (fun s => c39_embedMatrix (ι s) (A s)) (c39_embedTensor ι T) =
      c39_embedTensor ι (localFilterAct A T) := by
  let ι_all : ((s : Fin 4) → Fin (d₁ s)) ↪ ((s : Fin 4) → Fin (d₂ s)) :=
    ⟨fun a s => ι s (a s), fun a b h => funext fun s => (ι s).injective (congr_fun h s)⟩
  have hι_all : ∀ a, ι_all a = fun s => ι s (a s) := fun _ => rfl
  funext idx
  simp only [localFilterAct]
  rw [c39_sum_eq_sum_emb ι_all]
  · simp only [hι_all]
    by_cases h : ∀ s : Fin 4, ∃ x : Fin (d₁ s), ι s x = idx s
    · have hidx : idx = fun s => ι s (Classical.choose (h s)) :=
        funext fun s => (Classical.choose_spec (h s)).symm
      rw [hidx, c39_embedTensor_apply_emb]
      simp only [localFilterAct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c39_embedTensor_apply_emb]
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      exact c39_embedMatrix_apply_emb (ι s) (A s) (Classical.choose (h s)) (a s)
    · rw [c39_embedTensor_apply_neg ι (localFilterAct A T) h]
      obtain ⟨s₀, hs₀⟩ := Classical.not_forall.mp h
      refine Finset.sum_eq_zero fun a _ => ?_
      have hprod : (∏ s : Fin 4, c39_embedMatrix (ι s) (A s) (idx s) (ι s (a s))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
        rw [c39_embedMatrix_apply_neg (ι s₀) (A s₀) hs₀]
        have hne : idx s₀ ≠ ι s₀ (a s₀) := fun heq => hs₀ ⟨a s₀, heq.symm⟩
        simp only [hne, ite_false]
      rw [hprod, zero_mul]
  · intro j hj
    have hnj : ¬ ∀ s : Fin 4, ∃ x : Fin (d₁ s), ι s x = j s := by
      intro hall
      exact hj (fun s => Classical.choose (hall s)) (funext fun s => Classical.choose_spec (hall s))
    rw [c39_embedTensor_apply_neg ι T hnj, mul_zero]

def c39_rightEmb (d₁ d₂ : Fin 4 → ℕ) (s : Fin 4) : Fin (d₂ s) ↪ Fin (d₁ s + d₂ s) :=
  ⟨fun i => ⟨d₁ s + i.val, by have := i.isLt; omega⟩,
   fun a b h => Fin.ext (by have hv : d₁ s + a.val = d₁ s + b.val := congrArg Fin.val h; omega)⟩

lemma c40_sum_eq_sum_emb {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid M] (e : α ↪ β) (f : β → M)
    (hf : ∀ b : β, (¬ ∃ a : α, e a = b) → f b = 0) :
    ∑ b : β, f b = ∑ a : α, f (e a) := by
  classical
  rw [← Finset.sum_map Finset.univ e f]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
  apply hf b
  rintro ⟨a, rfl⟩
  exact hb (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩)

lemma c40_hermitian_entropy_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    -∑ i : n, hA.eigenvalues i * Real.log (hA.eigenvalues i) / Real.log 2 =
    -∑ i : n, hB.eigenvalues i * Real.log (hB.eigenvalues i) / Real.log 2 := by
  subst hAB; rfl

def c40_piEmb {d₁ d₂ : Fin 4 → ℕ} (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) :
    ((s : Fin 4) → Fin (d₁ s)) ↪ ((s : Fin 4) → Fin (d₂ s)) where
  toFun a s := ι s (a s)
  inj' a b h := funext fun s => (ι s).injective (congrFun h s)

lemma c40_tensorNormSq_embed {d₁ d₂ : Fin 4 → ℕ}
    (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) (T : Tensor 4 d₁) :
    tensorNormSq (c39_embedTensor ι T) = tensorNormSq T := by
  change ∑ idx : (s : Fin 4) → Fin (d₂ s), ‖c39_embedTensor ι T idx‖ ^ 2 =
    ∑ a : (s : Fin 4) → Fin (d₁ s), ‖T a‖ ^ 2
  rw [c40_sum_eq_sum_emb (c40_piEmb ι)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    change ‖c39_embedTensor ι T (fun s => ι s (a s))‖ ^ 2 = ‖T a‖ ^ 2
    rw [c39_embedTensor_apply_emb]
  · intro idx hneg
    have hnot : ¬ ∀ s : Fin 4, ∃ a : Fin (d₁ s), ι s a = idx s := by
      intro hall
      choose a ha using hall
      exact hneg ⟨a, funext ha⟩
    rw [c39_embedTensor_apply_neg ι T hnot, norm_zero, zero_pow (by norm_num)]

def c40_cutEmb {d₁ d₂ : Fin 4 → ℕ} (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) (L : Finset (Fin 4)) :
    ((s : ↥L) → Fin (d₁ s.1)) ↪ ((s : ↥L) → Fin (d₂ s.1)) where
  toFun a s := ι s.1 (a s)
  inj' a b h := funext fun s => (ι s.1).injective (congrFun h s)

def c40_complEmb {d₁ d₂ : Fin 4 → ℕ} (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) (L : Finset (Fin 4)) :
    ((s : {s : Fin 4 // s ∉ L}) → Fin (d₁ s.1)) ↪ ((s : {s : Fin 4 // s ∉ L}) → Fin (d₂ s.1)) where
  toFun c s := ι s.1 (c s)
  inj' a b h := funext fun s => (ι s.1).injective (congrFun h s)

def c40_prodEmb {a₁ a₂ b₁ b₂ : Fin 4 → ℕ}
    (ι₁ : ∀ s : Fin 4, Fin (a₁ s) ↪ Fin (b₁ s))
    (ι₂ : ∀ s : Fin 4, Fin (a₂ s) ↪ Fin (b₂ s)) (s : Fin 4) :
    Fin (a₁ s * a₂ s) ↪ Fin (b₁ s * b₂ s) where
  toFun idx :=
    let p := finProdFinEquiv.symm idx
    finProdFinEquiv (ι₁ s p.1, ι₂ s p.2)
  inj' i₁ i₂ h := by
    have h1 := finProdFinEquiv.injective h
    have hp1 := (ι₁ s).injective (congrArg Prod.fst h1)
    have hp2 := (ι₂ s).injective (congrArg Prod.snd h1)
    exact finProdFinEquiv.symm.injective (Prod.ext hp1 hp2)

def c40_powEmb {d₁ d₂ : Fin 4 → ℕ} (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) :
    (k : ℕ) → (s : Fin 4) → Fin (powDim4 d₁ k s) ↪ Fin (powDim4 d₂ k s)
  | 0, _ => Function.Embedding.refl (Fin 1)
  | k + 1, s => c40_prodEmb (c40_powEmb ι k) ι s

lemma c40_localFilterAct_rangeProj {d₁ d₂ : Fin 4 → ℕ}
    (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s))
    (Z : Tensor 4 d₂) (X : Tensor 4 d₁)
    (hmatch : ∀ a, Z (fun s => ι s (a s)) = X a) :
    localFilterAct (fun s => Matrix.diagonal (fun i => if ∃ a, ι s a = i then (1 : ℂ) else 0)) Z =
      c39_embedTensor ι X := by
  funext idx
  change ∑ j : (s : Fin 4) → Fin (d₂ s),
      (∏ s : Fin 4, Matrix.diagonal (fun i => if ∃ a, ι s a = i then (1 : ℂ) else 0) (idx s) (j s)) * Z j =
      c39_embedTensor ι X idx
  have hsum : ∑ j : (s : Fin 4) → Fin (d₂ s),
      (∏ s : Fin 4, Matrix.diagonal (fun i => if ∃ a, ι s a = i then (1 : ℂ) else 0) (idx s) (j s)) * Z j =
      (∏ s : Fin 4, (if ∃ a, ι s a = idx s then (1 : ℂ) else 0)) * Z idx := by
    rw [Finset.sum_eq_single idx]
    · simp only [Matrix.diagonal_apply_eq]
    · intro j _ hne
      have ⟨s, hs⟩ : ∃ s, idx s ≠ j s := by
        by_contra h
        push Not at h
        exact hne (funext h).symm
      have hprod : (∏ t : Fin 4, Matrix.diagonal (fun i => if ∃ a, ι t a = i then (1 : ℂ) else 0) (idx t) (j t)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ s)
        simp only [Matrix.diagonal_apply_ne _ hs]
      rw [hprod, zero_mul]
    · intro h; exact absurd (Finset.mem_univ idx) h
  rw [hsum]
  by_cases h : ∀ s : Fin 4, ∃ a : Fin (d₁ s), ι s a = idx s
  · choose a ha using h
    have hidx : idx = fun s => ι s (a s) := funext (fun s => (ha s).symm)
    rw [hidx, c39_embedTensor_apply_emb, hmatch]
    have hprod1 : (∏ s : Fin 4, (if ∃ a', ι s a' = ι s (a s) then (1 : ℂ) else 0)) = 1 := by
      apply Finset.prod_eq_one
      intro s _
      rw [if_pos ⟨a s, rfl⟩]
    rw [hprod1, one_mul]
  · rw [c39_embedTensor_apply_neg ι X h]
    push Not at h
    obtain ⟨s, hs⟩ := h
    have hprod0 : (∏ t : Fin 4, (if ∃ a, ι t a = idx t then (1 : ℂ) else 0)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ s)
      rw [if_neg (by rintro ⟨a, ha⟩; exact hs a ha)]
    rw [hprod0, zero_mul]

def c40_leftEmb (d₁ d₂ : Fin 4 → ℕ) (s : Fin 4) : Fin (d₁ s) ↪ Fin (d₁ s + d₂ s) :=
  ⟨Fin.castAdd (d₂ s), Fin.castAdd_injective _ _⟩

lemma c40_directSum_apply_left {dim₁ dim₂ : Fin 4 → ℕ}
    (T₁ : Tensor 4 dim₁) (T₂ : Tensor 4 dim₂) (a : (s : Fin 4) → Fin (dim₁ s)) :
    directSum T₁ T₂ (fun s => c40_leftEmb dim₁ dim₂ s (a s)) = T₁ a := by
  unfold directSum c40_leftEmb
  simp only [Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.is_lt, forall_const, ↓reduceDIte, Fin.eta]

lemma c40_directSum_ne_zero {dim₁ dim₂ : Fin 4 → ℕ}
    (T₁ : Tensor 4 dim₁) (T₂ : Tensor 4 dim₂) (hT₁ : T₁ ≠ 0) :
    directSum T₁ T₂ ≠ 0 := by
  intro h0
  apply hT₁
  funext a
  have h := congrFun h0 (fun s => c40_leftEmb dim₁ dim₂ s (a s))
  rw [c40_directSum_apply_left] at h
  exact h

lemma c40_powersetCard_card (n k : ℕ) :
    Fintype.card ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n))) = Nat.choose n k := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

noncomputable def c40_subsetEquiv (n k : ℕ) :
    Fin (Nat.choose n k) ≃ ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n))) :=
  (Fintype.equivFinOfCardEq (c40_powersetCard_card n k)).symm

lemma c40_subset_card {n k : ℕ} (S : ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n)))) :
    S.1.card = k :=
  (Finset.mem_powersetCard.mp S.2).2

lemma c40_subset_compl_card {n k : ℕ} (S : ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n)))) :
    S.1ᶜ.card = n - k := by
  rw [Finset.card_compl, Fintype.card_fin, c40_subset_card S]

def c40_mergeVec {dim₁ dim₂ : Fin 4 → ℕ} {n k : ℕ} (s : Fin 4)
    (a : Fin k → Fin (dim₁ s)) (b : Fin (n - k) → Fin (dim₂ s))
    (S : ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n)))) :
    Fin n → Fin (dim₁ s + dim₂ s) :=
  fun j =>
    if hj : j ∈ S.1 then
      c40_leftEmb dim₁ dim₂ s (a ((S.1.orderIsoOfFin (c40_subset_card S)).symm ⟨j, hj⟩))
    else
      c39_rightEmb dim₁ dim₂ s
        (b ((S.1ᶜ.orderIsoOfFin (c40_subset_compl_card S)).symm ⟨j, Finset.mem_compl.mpr hj⟩))

lemma c41_hermitian_entropy_embed {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    (H₁ : Matrix α α ℂ) (H₂ : Matrix β β ℂ) (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (h_emb : ∀ i j, H₂ (e i) (e j) = H₁ i j)
    (h_zero_l : ∀ x y, (∀ a, e a ≠ x) → H₂ x y = 0)
    (h_zero_r : ∀ x y, (∀ a, e a ≠ y) → H₂ x y = 0) :
    -∑ y : β, hH₂.eigenvalues y * Real.log (hH₂.eigenvalues y) / Real.log 2 =
    -∑ x : α, hH₁.eigenvalues x * Real.log (hH₁.eigenvalues x) / Real.log 2 := by
  classical
  let σ : α ⊕ {y : β // ∀ a, e a ≠ y} ≃ β :=
    { toFun := Sum.elim e Subtype.val
      invFun := fun y =>
        if h : ∃ a, e a = y then Sum.inl (Classical.choose h)
        else Sum.inr ⟨y, fun a ha => h ⟨a, ha⟩⟩
      left_inv := fun p => by
        cases p with
        | inl a =>
          have h : ∃ a', e a' = e a := ⟨a, rfl⟩
          simp only [Sum.elim_inl, h, ↓reduceDIte]
          exact congrArg Sum.inl (e.injective (Classical.choose_spec h))
        | inr b =>
          have h : ¬ ∃ a, e a = b.1 := fun ⟨a, ha⟩ => b.2 a ha
          simp only [Sum.elim_inr, h, ↓reduceDIte]
      right_inv := fun y => by
        by_cases h : ∃ a, e a = y
        · simp only [h, ↓reduceDIte, Sum.elim_inl, Classical.choose_spec h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr] }
  have hrm : ∀ M N : Matrix (α ⊕ {y : β // ∀ a, e a ≠ y}) (α ⊕ {y : β // ∀ a, e a ≠ y}) ℂ,
      Matrix.reindex σ σ M * Matrix.reindex σ σ N = Matrix.reindex σ σ (M * N) := fun M N => by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  have hH2_eq : H₂ = Matrix.reindex σ σ (Matrix.fromBlocks H₁ 0 0 0) := by
    ext x y; obtain ⟨p, rfl⟩ := σ.surjective x; obtain ⟨q, rfl⟩ := σ.surjective y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    cases p with
    | inl a => cases q with
      | inl b => exact h_emb a b
      | inr b => exact h_zero_r _ _ b.2
    | inr a => cases q with
      | inl b => exact h_zero_l _ _ a.2
      | inr b => exact h_zero_l _ _ a.2
  let U₁ : Matrix α α ℂ := (hH₁.eigenvectorUnitary : Matrix α α ℂ)
  have hU1_left : U₁.conjTranspose * U₁ = 1 := by
    simpa only [U₁, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH₁.eigenvectorUnitary.2)
  have hU1_right : U₁ * U₁.conjTranspose = 1 := by
    simpa only [U₁, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH₁.eigenvectorUnitary.2)
  have hU1_diag : U₁.conjTranspose * H₁ * U₁ = Matrix.diagonal (fun i => (hH₁.eigenvalues i : ℂ)) := by
    have hsp' : H₁ = U₁ * Matrix.diagonal (fun i => (hH₁.eigenvalues i : ℂ)) * U₁.conjTranspose := by
      simpa only [U₁, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
        Matrix.star_eq_conjTranspose] using hH₁.spectral_theorem
    calc U₁.conjTranspose * H₁ * U₁
        = (U₁.conjTranspose * U₁) * Matrix.diagonal (fun i => (hH₁.eigenvalues i : ℂ)) * (U₁.conjTranspose * U₁) := by
          conv_lhs => rw [hsp']
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hH₁.eigenvalues i : ℂ)) := by
          rw [hU1_left, Matrix.one_mul, Matrix.mul_one]
  let V : Matrix β β ℂ := Matrix.reindex σ σ (Matrix.fromBlocks U₁ 0 0 1)
  have hV_ct : V.conjTranspose = Matrix.reindex σ σ (Matrix.fromBlocks U₁.conjTranspose 0 0 1) := by
    simp only [V, Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_one]
  have hV1 : V.conjTranspose * V = 1 := by
    rw [hV_ct]; dsimp only [V]; rw [hrm]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_one, hU1_left, Matrix.fromBlocks_one, Matrix.reindex_apply,
      Matrix.submatrix_one_equiv]
  have hV2 : V * V.conjTranspose = 1 := by
    rw [hV_ct]; dsimp only [V]; rw [hrm]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_one, hU1_right, Matrix.fromBlocks_one, Matrix.reindex_apply,
      Matrix.submatrix_one_equiv]
  let d : β → ℝ := fun y => Sum.elim hH₁.eigenvalues (fun _ => 0) (σ.symm y)
  have hVHV : V.conjTranspose * H₂ * V = Matrix.diagonal (fun y => (d y : ℂ)) := by
    rw [hH2_eq, hV_ct]; dsimp only [V]; rw [hrm, hrm]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, hU1_diag]
    ext x y; obtain ⟨p, rfl⟩ := σ.surjective x; obtain ⟨q, rfl⟩ := σ.surjective y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.diagonal_apply, d]
    cases p with
    | inl a => cases q with
      | inl b => simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, Sum.elim_inl,
          σ.injective.eq_iff, Sum.inl.injEq]
      | inr b => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, σ.injective.eq_iff,
          reduceCtorEq, ↓reduceIte]
    | inr a => cases q with
      | inl b => simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, σ.injective.eq_iff,
          reduceCtorEq, ↓reduceIte]
      | inr b => simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Sum.elim_inr,
          Complex.ofReal_zero, ite_self]
  rw [← c9_hermitian_entropy_conj_unitary H₂ V hH₂ hV1 hV2]
  rw [c40_hermitian_entropy_congr hVHV (c9_hermitian_conj_unitary_isHermitian H₂ V hH₂)
    (c9_hermitian_diagonal_isHermitian d)]
  rw [c9_hermitian_entropy_diagonal d]
  congr 1; rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
  have hz : ∑ b : {y : β // ∀ a, e a ≠ y},
      d (σ (Sum.inr b)) * Real.log (d (σ (Sum.inr b))) / Real.log 2 = 0 :=
    Finset.sum_eq_zero fun b _ => by simp only [d, Equiv.symm_apply_apply, Sum.elim_inr, zero_mul, zero_div]
  rw [hz, add_zero]
  exact Finset.sum_congr rfl fun a _ => by simp only [d, Equiv.symm_apply_apply, Sum.elim_inl]

lemma c41_cutEntropy_embed {d₁ d₂ : Fin 4 → ℕ}
    (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) (X : Tensor 4 d₁) (L : Finset (Fin 4)) :
    cutEntropy (c39_embedTensor ι X) L = cutEntropy X L := by
  unfold cutEntropy
  have hNorm := c40_tensorNormSq_embed ι X
  have hNT_emb : ∀ a, normalizeTensor (c39_embedTensor ι X) (fun s => ι s (a s)) = normalizeTensor X a := by
    intro a; unfold normalizeTensor; rw [hNorm, c39_embedTensor_apply_emb]
  have hNT_neg : ∀ idx, (¬ ∀ s : Fin 4, ∃ a : Fin (d₁ s), ι s a = idx s) →
      normalizeTensor (c39_embedTensor ι X) idx = 0 := by
    intro idx h; unfold normalizeTensor; simp [c39_embedTensor_apply_neg ι X h]
  have hComb : ∀ a b, combineIdx L (c40_cutEmb ι L a) (c40_complEmb ι L b) =
      fun s => ι s (combineIdx L a b s) := by
    intro a b; funext s; unfold combineIdx; split_ifs <;> rfl
  refine c41_hermitian_entropy_embed (c40_cutEmb ι L)
    (reducedDensityMatrix X L) (reducedDensityMatrix (c39_embedTensor ι X) L)
    (reducedDensityMatrix_isHermitian X L) (reducedDensityMatrix_isHermitian (c39_embedTensor ι X) L) ?_ ?_ ?_
  · intro a b; unfold reducedDensityMatrix
    rw [c39_sum_eq_sum_emb (c40_complEmb ι L)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [hComb a c, hComb b c, hNT_emb, hNT_emb]
    · intro c hc
      have hnot : ¬ ∀ s : Fin 4, ∃ u, ι s u = combineIdx L (c40_cutEmb ι L a) c s := by
        intro hall
        apply hc (fun s => Classical.choose (hall s.1))
        funext s
        change ι s.1 (Classical.choose (hall s.1)) = c s
        exact (Classical.choose_spec (hall s.1)).trans (by unfold combineIdx; simp only [s.2, ↓reduceDIte])
      rw [hNT_neg _ hnot, zero_mul]
  · intro a' b' ha; unfold reducedDensityMatrix
    refine Finset.sum_eq_zero fun c _ => ?_
    have hnot : ¬ ∀ s : Fin 4, ∃ u, ι s u = combineIdx L a' c s := by
      intro hall
      apply ha (fun s => Classical.choose (hall s.1))
      funext s
      change ι s.1 (Classical.choose (hall s.1)) = a' s
      exact (Classical.choose_spec (hall s.1)).trans (by unfold combineIdx; simp only [s.2, ↓reduceDIte])
    rw [hNT_neg _ hnot, zero_mul]
  · intro a' b' hb; unfold reducedDensityMatrix
    refine Finset.sum_eq_zero fun c _ => ?_
    have hnot : ¬ ∀ s : Fin 4, ∃ u, ι s u = combineIdx L b' c s := by
      intro hall
      apply hb (fun s => Classical.choose (hall s.1))
      funext s
      change ι s.1 (Classical.choose (hall s.1)) = b' s
      exact (Classical.choose_spec (hall s.1)).trans (by unfold combineIdx; simp only [s.2, ↓reduceDIte])
    rw [hNT_neg _ hnot, star_zero, mul_zero]

lemma c41_squareCroftonPrice_le_embed {d₁ d₂ : Fin 4 → ℕ}
    (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) (X : Tensor 4 d₁) :
    squareCroftonSup X ≤ squareCroftonSup (c39_embedTensor ι X) := by
  unfold squareCroftonSup
  refine csSup_le ⟨squareCroftonEntropy (localFilterAct (fun _ => 1) X), fun _ => 1, fun _ => isUnit_one, rfl⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  let Y := c39_embedTensor ι X
  have hBdd : BddAbove {v | ∃ C, localInvertible C ∧ v = squareCroftonEntropy (localFilterAct C Y)} := by
    refine ⟨max (squareCroftonEntropy (0 : Tensor 4 d₂))
      (2 * (Real.log ((∏ s : Fin 4, d₂ s : ℕ) : ℝ) / Real.log 2)), ?_⟩
    rintro _ ⟨C, _, rfl⟩
    by_cases hZ : localFilterAct C Y = 0
    · rw [hZ]; exact le_max_left _ _
    · exact le_trans (c24_squareCroftonEntropy_le_squareCroftonPrice _ hZ)
        (le_trans (qte_squareCroftonPrice_le_dim_bound hZ) (le_max_right _ _))
  have hEnt : squareCroftonEntropy (localFilterAct A X) =
      squareCroftonEntropy (localFilterAct (fun s => c39_embedMatrix (ι s) (A s)) Y) := by
    rw [show localFilterAct (fun s => c39_embedMatrix (ι s) (A s)) Y =
      c39_embedTensor ι (localFilterAct A X) from c39_localFilterAct_embed ι A X]
    unfold squareCroftonEntropy; simp only [c41_cutEntropy_embed]
  rw [hEnt]
  exact le_csSup hBdd ⟨fun s => c39_embedMatrix (ι s) (A s), fun s => c39_embedMatrix_isUnit (ι s) (hA s), rfl⟩

lemma c41_tensorProd_embed {a₁ a₂ b₁ b₂ : Fin 4 → ℕ}
    (ι₁ : ∀ s : Fin 4, Fin (a₁ s) ↪ Fin (b₁ s)) (ι₂ : ∀ s : Fin 4, Fin (a₂ s) ↪ Fin (b₂ s))
    (T : Tensor 4 a₁) (U : Tensor 4 a₂) :
    tensorProd (c39_embedTensor ι₁ T) (c39_embedTensor ι₂ U) =
      c39_embedTensor (c40_prodEmb ι₁ ι₂) (tensorProd T U) := by
  have hprod : ∀ s y, c40_prodEmb ι₁ ι₂ s y =
      finProdFinEquiv (ι₁ s (finProdFinEquiv.symm y).1, ι₂ s (finProdFinEquiv.symm y).2) :=
    fun _ _ => rfl
  funext idx
  by_cases h : ∀ s : Fin 4, ∃ x, c40_prodEmb ι₁ ι₂ s x = idx s
  · choose x hx using h
    have hidx : idx = fun s => c40_prodEmb ι₁ ι₂ s (x s) := funext fun s => (hx s).symm
    rw [hidx, c39_embedTensor_apply_emb]
    unfold tensorProd
    have h1 : (fun s => (finProdFinEquiv.symm (c40_prodEmb ι₁ ι₂ s (x s))).1) =
        fun s => ι₁ s (finProdFinEquiv.symm (x s)).1 := by
      funext s; rw [hprod, Equiv.symm_apply_apply]
    have h2 : (fun s => (finProdFinEquiv.symm (c40_prodEmb ι₁ ι₂ s (x s))).2) =
        fun s => ι₂ s (finProdFinEquiv.symm (x s)).2 := by
      funext s; rw [hprod, Equiv.symm_apply_apply]
    rw [h1, h2, c39_embedTensor_apply_emb, c39_embedTensor_apply_emb]
  · rw [c39_embedTensor_apply_neg _ _ h]; unfold tensorProd
    by_cases h1 : ∀ s : Fin 4, ∃ u, ι₁ s u = (finProdFinEquiv.symm (idx s)).1
    · have h2 : ¬ ∀ s : Fin 4, ∃ v, ι₂ s v = (finProdFinEquiv.symm (idx s)).2 := by
        intro h2; apply h; intro s
        obtain ⟨u, hu⟩ := h1 s; obtain ⟨v, hv⟩ := h2 s
        refine ⟨finProdFinEquiv (u, v), ?_⟩
        rw [hprod, Equiv.symm_apply_apply, hu, hv, Prod.mk.eta, Equiv.apply_symm_apply]
      rw [c39_embedTensor_apply_neg _ _ h2, mul_zero]
    · rw [c39_embedTensor_apply_neg _ _ h1, zero_mul]

lemma c41_tensorPow_embed {d₁ d₂ : Fin 4 → ℕ}
    (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) (X : Tensor 4 d₁) (m : ℕ) :
    tensorPow4 (c39_embedTensor ι X) m =
      c39_embedTensor (c40_powEmb ι m) (tensorPow4 X m) := by
  induction m with
  | zero =>
    funext idx
    have h := c39_embedTensor_apply_emb (fun _ : Fin 4 => Function.Embedding.refl (Fin 1)) (diagonal 4 1) idx
    exact h.symm
  | succ m ih =>
    simp only [tensorPow4, c40_powEmb, ih]
    exact c41_tensorProd_embed (c40_powEmb ι m) ι (tensorPow4 X m) X

lemma c41_qte_reg_le_of_rangeMatch {d₁ d₂ : Fin 4 → ℕ}
    (ι : ∀ s : Fin 4, Fin (d₁ s) ↪ Fin (d₂ s)) (X : Tensor 4 d₁) (Z : Tensor 4 d₂)
    (hX : X ≠ 0) (hmatch : ∀ a, Z (fun s => ι s (a s)) = X a) :
    qte_regSquareCroftonPrice X ≤ qte_regSquareCroftonPrice Z := by
  have hEmbed : qte_regSquareCroftonPrice X ≤ qte_regSquareCroftonPrice (c39_embedTensor ι X) := by
    refine le_of_tendsto_of_tendsto (qte_reg_exists hX)
      (qte_reg_exists (c39_embedTensor_ne_zero ι hX)) (Filter.Eventually.of_forall fun k => ?_)
    dsimp only
    rw [c41_tensorPow_embed]
    exact div_le_div_of_nonneg_right (c41_squareCroftonPrice_le_embed (c40_powEmb ι k) _) (Nat.cast_nonneg k)
  have hP := c40_localFilterAct_rangeProj ι Z X hmatch
  have hne : localFilterAct (fun s => Matrix.diagonal (fun i => if ∃ a, ι s a = i then (1 : ℂ) else 0)) Z ≠ 0 := by
    rw [hP]; exact c39_embedTensor_ne_zero ι hX
  exact le_trans hEmbed (by rw [← hP]; exact qte_reg_mono Z _ hne)

lemma c41_tensorPow_ne_zero {d : Fin 4 → ℕ} {T : Tensor 4 d} (hT : T ≠ 0) (m : ℕ) :
    tensorPow4 T m ≠ 0 := by
  induction m with
  | zero => exact c24_diagonal_one_ne_zero
  | succ m ih => exact c33_tensorProd_ne_zero ih hT

def c41_snocEquiv {k : ℕ} {α : Type*} : ((Fin k → α) × α) ≃ (Fin (k + 1) → α) where
  toFun p j := if h : j.val < k then p.1 ⟨j.val, h⟩ else p.2
  invFun f := (fun j => f j.castSucc, f (Fin.last k))
  left_inv := fun ⟨g, x⟩ => Prod.ext
    (funext fun j => by simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta])
    (by simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte])
  right_inv := fun f => funext fun j => by
    by_cases h : j.val < k
    · simp only [h, ↓reduceDIte]; exact congrArg f (Fin.ext rfl)
    · simp only [h, ↓reduceDIte]; exact congrArg f (Fin.ext (by rw [Fin.val_last]; omega))

lemma c41_snocEquiv_castSucc {k : ℕ} {α : Type*} (p : (Fin k → α) × α) (j : Fin k) :
    c41_snocEquiv p j.castSucc = p.1 j := by
  change (if h : j.castSucc.val < k then p.1 ⟨j.castSucc.val, h⟩ else p.2) = p.1 j
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]

lemma c41_snocEquiv_last {k : ℕ} {α : Type*} (p : (Fin k → α) × α) :
    c41_snocEquiv p (Fin.last k) = p.2 := by
  change (if h : (Fin.last k).val < k then p.1 ⟨(Fin.last k).val, h⟩ else p.2) = p.2
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]

def c41_powIdxEquiv (d : Fin 4 → ℕ) : (m : ℕ) → (s : Fin 4) → Fin (powDim4 d m s) ≃ (Fin m → Fin (d s))
  | 0, _ =>
    { toFun := fun _ j => j.elim0
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun x => Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp x.2)).symm
      right_inv := fun _ => funext fun j => j.elim0 }
  | m + 1, s =>
    (finProdFinEquiv.symm.trans ((c41_powIdxEquiv d m s).prodCongr (Equiv.refl _))).trans c41_snocEquiv

lemma c41_tensorPow_apply {d : Fin 4 → ℕ} (T : Tensor 4 d) (m : ℕ)
    (idx : (s : Fin 4) → Fin (powDim4 d m s)) :
    tensorPow4 T m idx = ∏ j : Fin m, T (fun s => c41_powIdxEquiv d m s (idx s) j) := by
  induction m with
  | zero =>
    dsimp only [powDim4] at idx
    simp only [tensorPow4, diagonal, Finset.univ_eq_empty, Finset.prod_empty]
    split_ifs with h'
    · rfl
    · exact absurd (fun s t => Subsingleton.elim (idx s) (idx t)) h'
  | succ m ih =>
    simp only [tensorPow4, tensorProd, ih, Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => congrArg T (funext fun s => ?_)
      exact (c41_snocEquiv_castSucc
        (c41_powIdxEquiv d m s (finProdFinEquiv.symm (idx s)).1, (finProdFinEquiv.symm (idx s)).2) j).symm
    · refine congrArg T (funext fun s => ?_)
      exact (c41_snocEquiv_last
        (c41_powIdxEquiv d m s (finProdFinEquiv.symm (idx s)).1, (finProdFinEquiv.symm (idx s)).2)).symm

lemma c41_leftEmb_val (d₁ d₂ : Fin 4 → ℕ) (s : Fin 4) (a : Fin (d₁ s)) :
    (c40_leftEmb d₁ d₂ s a).val = a.val := rfl

lemma c41_rightEmb_val (d₁ d₂ : Fin 4 → ℕ) (s : Fin 4) (b : Fin (d₂ s)) :
    (c39_rightEmb d₁ d₂ s b).val = d₁ s + b.val := rfl

lemma c41_directSum_apply_right {dim₁ dim₂ : Fin 4 → ℕ}
    (T₁ : Tensor 4 dim₁) (T₂ : Tensor 4 dim₂) (b : (s : Fin 4) → Fin (dim₂ s)) :
    directSum T₁ T₂ (fun s => c39_rightEmb dim₁ dim₂ s (b s)) = T₂ b := by
  unfold directSum
  have h1 : ¬ ∀ s : Fin 4, (c39_rightEmb dim₁ dim₂ s (b s)).val < dim₁ s := by
    intro h; have h0 := h 0; rw [c41_rightEmb_val] at h0; omega
  have h2 : ∀ s : Fin 4, dim₁ s ≤ (c39_rightEmb dim₁ dim₂ s (b s)).val := by
    intro s; rw [c41_rightEmb_val]; omega
  simp only [h1, h2, ↓reduceDIte]
  exact congrArg T₂ (funext fun s => Fin.ext (by
    change (c39_rightEmb dim₁ dim₂ s (b s)).val - dim₁ s = (b s).val
    rw [c41_rightEmb_val]
    omega))

lemma c41_mergeVec_lt_iff {dim₁ dim₂ : Fin 4 → ℕ} {n k : ℕ} (s : Fin 4)
    (a : Fin k → Fin (dim₁ s)) (b : Fin (n - k) → Fin (dim₂ s))
    (S : ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n)))) (j : Fin n) :
    (c40_mergeVec s a b S j).val < dim₁ s ↔ j ∈ S.1 := by
  unfold c40_mergeVec; split_ifs with hj
  · exact iff_of_true (by rw [c41_leftEmb_val]; exact (a _).2) hj
  · exact iff_of_false (by rw [c41_rightEmb_val]; omega) hj

lemma c41_mergeVec_injective {dim₁ dim₂ : Fin 4 → ℕ} {n k : ℕ} (s : Fin 4) :
    Function.Injective (fun p : (Fin k → Fin (dim₁ s)) × (Fin (n - k) → Fin (dim₂ s)) ×
      ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n))) =>
        c40_mergeVec s p.1 p.2.1 p.2.2) := by
  rintro ⟨a₁, b₁, S₁⟩ ⟨a₂, b₂, S₂⟩ h
  dsimp only at h
  have hS : S₁ = S₂ := Subtype.ext (Finset.ext fun j => by
    rw [← c41_mergeVec_lt_iff s a₁ b₁ S₁ j, h, c41_mergeVec_lt_iff])
  subst hS
  have ha : a₁ = a₂ := funext fun i => by
    let p := (S₁.1.orderIsoOfFin (c40_subset_card S₁)) i
    have hj := congrFun h p.1
    unfold c40_mergeVec at hj; simp only [p.2, ↓reduceDIte] at hj
    have hval := (c40_leftEmb dim₁ dim₂ s).injective hj
    have heq : ∀ h', (S₁.1.orderIsoOfFin (c40_subset_card S₁)).symm ⟨p.1, h'⟩ = i := fun h' => by
      have hp : (⟨p.1, h'⟩ : ↥S₁.1) = (S₁.1.orderIsoOfFin (c40_subset_card S₁)) i := Subtype.ext rfl
      rw [hp, OrderIso.symm_apply_apply]
    simpa only [heq] using hval
  have hb : b₁ = b₂ := funext fun i => by
    let p := (S₁.1ᶜ.orderIsoOfFin (c40_subset_compl_card S₁)) i
    have hnot : p.1 ∉ S₁.1 := Finset.mem_compl.mp p.2
    have hj := congrFun h p.1
    unfold c40_mergeVec at hj; simp only [hnot, ↓reduceDIte] at hj
    have hval := (c39_rightEmb dim₁ dim₂ s).injective hj
    have heq : ∀ h', (S₁.1ᶜ.orderIsoOfFin (c40_subset_compl_card S₁)).symm ⟨p.1, h'⟩ = i := fun h' => by
      have hp : (⟨p.1, h'⟩ : ↥S₁.1ᶜ) = (S₁.1ᶜ.orderIsoOfFin (c40_subset_compl_card S₁)) i := Subtype.ext rfl
      rw [hp, OrderIso.symm_apply_apply]
    simpa only [heq] using hval
  simp only [ha, hb]

lemma c41_binomial_slice_reg_le {dim₁ dim₂ : Fin 4 → ℕ}
    (T₁ : Tensor 4 dim₁) (T₂ : Tensor 4 dim₂) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (k : ℝ) * qte_regSquareCroftonPrice T₁ + ((n - k : ℕ) : ℝ) * qte_regSquareCroftonPrice T₂ +
      2 * (Real.log (Nat.choose n k : ℝ) / Real.log 2) ≤
      (n : ℝ) * qte_regSquareCroftonPrice (directSum T₁ T₂) := by
  let d₁₂ := fun s => dim₁ s + dim₂ s
  let X := tensorProd (tensorProd (tensorPow4 T₁ k) (tensorPow4 T₂ (n - k))) (diagonal 4 (Nat.choose n k))
  let ι : ∀ s : Fin 4,
      Fin ((powDim4 dim₁ k s * powDim4 dim₂ (n - k) s) * Nat.choose n k) ↪ Fin (powDim4 d₁₂ n s) :=
    fun s =>
      { toFun := fun x =>
          let p := finProdFinEquiv.symm x
          let ab := finProdFinEquiv.symm p.1
          (c41_powIdxEquiv d₁₂ n s).symm
            (c40_mergeVec s (c41_powIdxEquiv dim₁ k s ab.1)
              (c41_powIdxEquiv dim₂ (n - k) s ab.2) (c40_subsetEquiv n k p.2))
        inj' := fun x₁ x₂ h => by
          dsimp only at h
          have h0 := (c41_powIdxEquiv d₁₂ n s).symm.injective h
          have h1 : (c41_powIdxEquiv dim₁ k s (finProdFinEquiv.symm (finProdFinEquiv.symm x₁).1).1,
              c41_powIdxEquiv dim₂ (n - k) s (finProdFinEquiv.symm (finProdFinEquiv.symm x₁).1).2,
              c40_subsetEquiv n k (finProdFinEquiv.symm x₁).2) =
              (c41_powIdxEquiv dim₁ k s (finProdFinEquiv.symm (finProdFinEquiv.symm x₂).1).1,
              c41_powIdxEquiv dim₂ (n - k) s (finProdFinEquiv.symm (finProdFinEquiv.symm x₂).1).2,
              c40_subsetEquiv n k (finProdFinEquiv.symm x₂).2) :=
            c41_mergeVec_injective s h0
          have ha := (c41_powIdxEquiv dim₁ k s).injective (congrArg Prod.fst h1)
          have hb := (c41_powIdxEquiv dim₂ (n - k) s).injective (congrArg (fun q => q.2.1) h1)
          have hc := (c40_subsetEquiv n k).injective (congrArg (fun q => q.2.2) h1)
          exact finProdFinEquiv.symm.injective
            (Prod.ext (finProdFinEquiv.symm.injective (Prod.ext ha hb)) hc) }
  have hmatch : ∀ x, tensorPow4 (directSum T₁ T₂) n (fun s => ι s (x s)) = X x := by
    intro x
    let c := fun s => (finProdFinEquiv.symm (x s)).2
    let a := fun s => (finProdFinEquiv.symm (finProdFinEquiv.symm (x s)).1).1
    let b := fun s => (finProdFinEquiv.symm (finProdFinEquiv.symm (x s)).1).2
    let S := fun s => c40_subsetEquiv n k (c s)
    let fa := fun s => c41_powIdxEquiv dim₁ k s (a s)
    let fb := fun s => c41_powIdxEquiv dim₂ (n - k) s (b s)
    rw [c41_tensorPow_apply]
    have hstep : (∏ j : Fin n, directSum T₁ T₂ (fun s => c41_powIdxEquiv d₁₂ n s (ι s (x s)) j)) =
        ∏ j : Fin n, directSum T₁ T₂ (fun s => c40_mergeVec s (fa s) (fb s) (S s) j) := by
      refine Finset.prod_congr rfl fun j _ => congrArg (directSum T₁ T₂) (funext fun s => ?_)
      have hι : ι s (x s) = (c41_powIdxEquiv d₁₂ n s).symm (c40_mergeVec s (fa s) (fb s) (S s)) := rfl
      rw [hι, Equiv.apply_symm_apply]
    rw [hstep]
    by_cases hEq : ∀ s t : Fin 4, c s = c t
    · have hS_eq : ∀ s : Fin 4, S s = S 0 := fun s => congrArg (c40_subsetEquiv n k) (hEq s 0)
      have hX : X x = (∏ i : Fin k, T₁ (fun s => fa s i)) * (∏ i : Fin (n - k), T₂ (fun s => fb s i)) := by
        simp only [X, tensorProd, diagonal, c41_tensorPow_apply]
        split_ifs with hcond
        · rw [mul_one]
        · exact absurd hEq hcond
      rw [hX, ← Finset.prod_mul_prod_compl (S 0).1]
      congr 1
      · rw [← Finset.prod_attach (S 0).1]
        refine (Fintype.prod_equiv ((S 0).1.orderIsoOfFin (c40_subset_card (S 0))).toEquiv _ _ fun i => ?_).symm
        let p := (S 0).1.orderIsoOfFin (c40_subset_card (S 0)) i
        have hvec : (fun s => c40_mergeVec s (fa s) (fb s) (S s) p.1) =
            fun s => c40_leftEmb dim₁ dim₂ s (fa s i) := by
          funext s; rw [hS_eq s]; unfold c40_mergeVec
          simp only [p.2, ↓reduceDIte]
          congr 2
          exact ((S 0).1.orderIsoOfFin (c40_subset_card (S 0))).symm_apply_apply i
        change (T₁ fun s => fa s i) = directSum T₁ T₂ (fun s => c40_mergeVec s (fa s) (fb s) (S s) p.1)
        rw [hvec, c40_directSum_apply_left]
      · rw [← Finset.prod_attach (S 0).1ᶜ]
        refine (Fintype.prod_equiv ((S 0).1ᶜ.orderIsoOfFin (c40_subset_compl_card (S 0))).toEquiv _ _ fun i => ?_).symm
        let p := (S 0).1ᶜ.orderIsoOfFin (c40_subset_compl_card (S 0)) i
        have hnot : p.1 ∉ (S 0).1 := Finset.mem_compl.mp p.2
        have hvec : (fun s => c40_mergeVec s (fa s) (fb s) (S s) p.1) =
            fun s => c39_rightEmb dim₁ dim₂ s (fb s i) := by
          funext s; rw [hS_eq s]; unfold c40_mergeVec
          simp only [hnot, ↓reduceDIte]
          congr 2
          exact ((S 0).1ᶜ.orderIsoOfFin (c40_subset_compl_card (S 0))).symm_apply_apply i
        change (T₂ fun s => fb s i) = directSum T₁ T₂ (fun s => c40_mergeVec s (fa s) (fb s) (S s) p.1)
        rw [hvec, c41_directSum_apply_right]
    · have hX : X x = 0 := by
        have hEq' : ¬ ∀ s t : Fin 4, (finProdFinEquiv.symm (x s)).2 = (finProdFinEquiv.symm (x t)).2 := hEq
        simp only [X, tensorProd, diagonal, hEq', ↓reduceIte, mul_zero]
      rw [hX]
      obtain ⟨s₁, hs₁⟩ := Classical.not_forall.mp hEq
      obtain ⟨s₂, hne⟩ := Classical.not_forall.mp hs₁
      have hSne : (S s₁).1 ≠ (S s₂).1 := fun h => hne ((c40_subsetEquiv n k).injective (Subtype.ext h))
      have hnsub : ¬ (S s₁).1 ⊆ (S s₂).1 := fun hsub =>
        hSne (Finset.eq_of_subset_of_card_le hsub (by rw [c40_subset_card, c40_subset_card]))
      rw [Finset.not_subset] at hnsub
      obtain ⟨j₀, hj1, hj2⟩ := hnsub
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      unfold directSum
      have hlt1 : (c40_mergeVec s₁ (fa s₁) (fb s₁) (S s₁) j₀).val < dim₁ s₁ :=
        (c41_mergeVec_lt_iff s₁ (fa s₁) (fb s₁) (S s₁) j₀).mpr hj1
      have hlt2 : ¬ (c40_mergeVec s₂ (fa s₂) (fb s₂) (S s₂) j₀).val < dim₁ s₂ :=
        mt (c41_mergeVec_lt_iff s₂ (fa s₂) (fb s₂) (S s₂) j₀).mp hj2
      have hcond1 : ¬ ∀ s : Fin 4, (c40_mergeVec s (fa s) (fb s) (S s) j₀).val < dim₁ s :=
        fun h => hlt2 (h s₂)
      have hcond2 : ¬ ∀ s : Fin 4, dim₁ s ≤ (c40_mergeVec s (fa s) (fb s) (S s) j₀).val :=
        fun h => Nat.not_le_of_gt hlt1 (h s₁)
      simp only [hcond1, hcond2, ↓reduceDIte]
  have hch : 1 ≤ Nat.choose n k := Nat.choose_pos (Nat.le_of_lt hkn)
  have hdiag_ne : (diagonal 4 (Nat.choose n k) : Tensor 4 (fun _ => Nat.choose n k)) ≠ 0 := by
    intro h0
    have hval : diagonal 4 (Nat.choose n k) (fun _ => ⟨0, hch⟩) = 0 := congrFun h0 _
    unfold diagonal at hval
    split_ifs at hval with h'
    · exact one_ne_zero hval
    · exact h' (fun _ _ => rfl)
  have hXne : X ≠ 0 := c33_tensorProd_ne_zero (c33_tensorProd_ne_zero (c41_tensorPow_ne_zero hT₁ k)
    (c41_tensorPow_ne_zero hT₂ (n - k))) hdiag_ne
  have h1 := c41_qte_reg_le_of_rangeMatch ι X (tensorPow4 (directSum T₁ T₂) n) hXne hmatch
  rw [qte_reg_pow (c40_directSum_ne_zero T₁ T₂ hT₁) n (by omega)] at h1
  have h2 := qte_reg_superadd (c33_tensorProd_ne_zero (c41_tensorPow_ne_zero hT₁ k) (c41_tensorPow_ne_zero hT₂ (n - k))) hdiag_ne
  have h3 := qte_reg_superadd (c41_tensorPow_ne_zero hT₁ k) (c41_tensorPow_ne_zero hT₂ (n - k))
  rw [qte_reg_pow hT₁ k hk0, qte_reg_pow hT₂ (n - k) (Nat.sub_pos_of_lt hkn)] at h3
  rw [qte_reg_diagonal (Nat.choose n k) hch, mul_div_assoc] at h2
  change qte_regSquareCroftonPrice
    (tensorProd (tensorProd (tensorPow4 T₁ k) (tensorPow4 T₂ (n - k))) (diagonal 4 (Nat.choose n k))) ≤
    (n : ℝ) * qte_regSquareCroftonPrice (directSum T₁ T₂) at h1
  linarith

theorem c41_qte_reg_directSum_lse {dim₁ dim₂ : Fin 4 → ℕ}
    (T₁ : Tensor 4 dim₁) (T₂ : Tensor 4 dim₂) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) :
    (2 : ℝ) ^ (qte_regSquareCroftonPrice T₁ / 2) +
      (2 : ℝ) ^ (qte_regSquareCroftonPrice T₂ / 2) ≤
      (2 : ℝ) ^ (qte_regSquareCroftonPrice (directSum T₁ T₂) / 2) := by
  let a := (2 : ℝ) ^ (qte_regSquareCroftonPrice T₁ / 2)
  let b := (2 : ℝ) ^ (qte_regSquareCroftonPrice T₂ / 2)
  let c := (2 : ℝ) ^ (qte_regSquareCroftonPrice (directSum T₁ T₂) / 2)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : qte_regSquareCroftonPrice T₁ ≤ qte_regSquareCroftonPrice (directSum T₁ T₂) :=
    c41_qte_reg_le_of_rangeMatch (c40_leftEmb dim₁ dim₂) T₁ (directSum T₁ T₂) hT₁
      (c40_directSum_apply_left T₁ T₂)
  have h2 : qte_regSquareCroftonPrice T₂ ≤ qte_regSquareCroftonPrice (directSum T₁ T₂) :=
    c41_qte_reg_le_of_rangeMatch (c39_rightEmb dim₁ dim₂) T₂ (directSum T₁ T₂) hT₂
      (c41_directSum_apply_right T₁ T₂)
  have ha_le : a ≤ c := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hb_le : b ≤ c := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hratio : (a + b) / c ≤ 1 := by
    refine c39_pow_le_add_one_imp_le_one ((a + b) / c) fun n _hn => ?_
    rw [div_pow, div_le_iff₀ (pow_pos hc n), add_pow]
    have hterm : ∀ k ∈ Finset.range (n + 1), a ^ k * b ^ (n - k) * (Nat.choose n k : ℝ) ≤ c ^ n := by
      intro k hk
      have hkn_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        exact pow_le_pow_left₀ hb.le hb_le n
      · rcases eq_or_lt_of_le hkn_le with rfl | hkn
        · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
          exact pow_le_pow_left₀ ha.le ha_le k
        · have hslice := c41_binomial_slice_reg_le T₁ T₂ hT₁ hT₂ hk0 hkn
          have hexp : (k : ℝ) * (qte_regSquareCroftonPrice T₁ / 2) +
              ((n - k : ℕ) : ℝ) * (qte_regSquareCroftonPrice T₂ / 2) +
              Real.log (Nat.choose n k : ℝ) / Real.log 2 ≤
              (n : ℝ) * (qte_regSquareCroftonPrice (directSum T₁ T₂) / 2) := by linarith
          have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
          have hlhs : (2 : ℝ) ^ ((k : ℝ) * (qte_regSquareCroftonPrice T₁ / 2) +
              ((n - k : ℕ) : ℝ) * (qte_regSquareCroftonPrice T₂ / 2) +
              Real.log (Nat.choose n k : ℝ) / Real.log 2) =
              a ^ k * b ^ (n - k) * (Nat.choose n k : ℝ) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
            have hpow : ∀ (x : ℝ) (m : ℕ), (2 : ℝ) ^ ((m : ℝ) * x) = ((2 : ℝ) ^ x) ^ m := fun x m => by
              rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
            have hlog : (2 : ℝ) ^ (Real.log (Nat.choose n k : ℝ) / Real.log 2) = (Nat.choose n k : ℝ) := by
              rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ (ne_of_gt c28_log2_pos),
                Real.exp_log (Nat.cast_pos.mpr (Nat.choose_pos hkn_le))]
            rw [hpow, hpow, hlog]
          have hrhs : (2 : ℝ) ^ ((n : ℝ) * (qte_regSquareCroftonPrice (directSum T₁ T₂) / 2)) = c ^ n := by
            rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          linarith
    calc ∑ k ∈ Finset.range (n + 1), a ^ k * b ^ (n - k) * (Nat.choose n k : ℝ)
        ≤ (Finset.range (n + 1)).card • c ^ n := Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((n : ℝ) + 1) * c ^ n := by
        rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact (div_le_one hc).mp hratio

lemma c42_check_sq_def {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    squareCroftonEntropy T =
      (1 - Real.sqrt 2 / 2) * (cutEntropy T {0} + cutEntropy T {1} + cutEntropy T {2} + cutEntropy T {3}) +
      (Real.sqrt 2 - 1) * (cutEntropy T {0, 1} + cutEntropy T {1, 2}) := by
  rfl

noncomputable def c42_sepPos1D {N : ℕ} (f : Fin N → ℝ) (L : Finset (Fin N)) : ℝ :=
  if hL : L.Nonempty ∧ Lᶜ.Nonempty then
    max 0 (Lᶜ.inf' hL.2 f - L.sup' hL.1 f)
  else 0

lemma c42_sepPos1D_of_pos {N : ℕ} (f : Fin N → ℝ) (L : Finset (Fin N))
    (hL : L.Nonempty ∧ Lᶜ.Nonempty) :
    c42_sepPos1D f L = max 0 (Lᶜ.inf' hL.2 f - L.sup' hL.1 f) := by
  unfold c42_sepPos1D
  split
  · rfl
  · contradiction

end QTE
