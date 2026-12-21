module

public import Solution.Defs

@[expose] public section

/-! # Internal Proof Engine — Part 1 of 4 -/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace QTE

noncomputable def weightedDiagonal (n q : ℕ) [NeZero n] (p : Fin q → ℝ) : Tensor n (fun _ => q) :=
  fun idx => if ∀ s t, idx s = idx t then (Real.sqrt (p (idx 0)) : ℂ) else 0

noncomputable def shannonEntropy {q : ℕ} (p : Fin q → ℝ) : ℝ :=
  -∑ j, p j * Real.log (p j) / Real.log 2

noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  shannonEntropy (fun j : Fin 2 => if j = 0 then p else 1 - p)

structure PriceSystem (n d : ℕ) (dim : Fin n → ℕ) where
  H : Tensor n dim → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ
  invariant_diagonal_rescale :
    ∀ (T : Tensor n dim) (x : Fin n → EuclideanSpace ℝ (Fin d))
      (c : ∀ s, Fin (dim s) → ℂ), (∀ s j, c s j ≠ 0) →
      H (fun idx => (∏ s, c s (idx s)) * T idx) x = H T x

lemma tpe_binaryEntropy_eq (p : ℝ) :
    binaryEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 := by
  unfold binaryEntropy shannonEntropy
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  ring

lemma tpe_log_sum_exp_le (a b p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p + p * a + (1 - p) * b ≤
      Real.log ((2 : ℝ) ^ a + (2 : ℝ) ^ b) / Real.log 2 := by
  rw [tpe_binaryEntropy_eq]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2a : (0 : ℝ) < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have h2b : (0 : ℝ) < (2 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num) b
  set S : ℝ := (2 : ℝ) ^ a + (2 : ℝ) ^ b with hS_def
  have hS : 0 < S := by positivity
  have hlog2a : Real.log ((2 : ℝ) ^ a) = a * Real.log 2 := Real.log_rpow (by norm_num) a
  have hlog2b : Real.log ((2 : ℝ) ^ b) = b * Real.log 2 := Real.log_rpow (by norm_num) b
  rw [show -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 + p * a + (1 - p) * b =
      (-(p * Real.log p + (1 - p) * Real.log (1 - p)) + p * (a * Real.log 2) +
        (1 - p) * (b * Real.log 2)) / Real.log 2 by field_simp [ne_of_gt hlog2]]
  apply div_le_div_of_nonneg_right _ (le_of_lt hlog2)
  rw [← hlog2a, ← hlog2b]
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp only [zero_mul, sub_zero, Real.log_one, mul_zero, add_zero, one_mul, neg_zero, zero_add]
    exact Real.log_le_log h2b (by linarith)
  · rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
    · simp only [sub_self, zero_mul, Real.log_one, mul_zero, add_zero, one_mul, neg_zero, zero_add]
      exact Real.log_le_log h2a (by linarith)
    · have hq_pos : 0 < 1 - p := by linarith
      have h1 : Real.log ((2 : ℝ) ^ a / (p * S)) ≤ (2 : ℝ) ^ a / (p * S) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log ((2 : ℝ) ^ b / ((1 - p) * S)) ≤ (2 : ℝ) ^ b / ((1 - p) * S) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h1' : Real.log ((2 : ℝ) ^ a / (p * S)) =
          Real.log ((2 : ℝ) ^ a) - Real.log p - Real.log S := by
        rw [Real.log_div (ne_of_gt h2a) (ne_of_gt (mul_pos hp_pos hS)),
            Real.log_mul (ne_of_gt hp_pos) (ne_of_gt hS)]
        ring
      have h2' : Real.log ((2 : ℝ) ^ b / ((1 - p) * S)) =
          Real.log ((2 : ℝ) ^ b) - Real.log (1 - p) - Real.log S := by
        rw [Real.log_div (ne_of_gt h2b) (ne_of_gt (mul_pos hq_pos hS)),
            Real.log_mul (ne_of_gt hq_pos) (ne_of_gt hS)]
        ring
      have hm1 : p * (Real.log ((2 : ℝ) ^ a) - Real.log p - Real.log S) ≤
          p * ((2 : ℝ) ^ a / (p * S) - 1) := by
        rw [← h1']; exact mul_le_mul_of_nonneg_left h1 (le_of_lt hp_pos)
      have hm2 : (1 - p) * (Real.log ((2 : ℝ) ^ b) - Real.log (1 - p) - Real.log S) ≤
          (1 - p) * ((2 : ℝ) ^ b / ((1 - p) * S) - 1) := by
        rw [← h2']; exact mul_le_mul_of_nonneg_left h2 (le_of_lt hq_pos)
      have hrhs : p * ((2 : ℝ) ^ a / (p * S) - 1) +
          (1 - p) * ((2 : ℝ) ^ b / ((1 - p) * S) - 1) = 0 := by
        have hpne : p ≠ 0 := ne_of_gt hp_pos
        have hqne : 1 - p ≠ 0 := ne_of_gt hq_pos
        have hSne : S ≠ 0 := ne_of_gt hS
        field_simp [hpne, hqne, hSne]
        rw [hS_def]; ring
      linarith

lemma tpe_log_sum_exp_attain (a b : ℝ) :
    ∃ p : Set.Icc (0 : ℝ) 1,
      binaryEntropy p + (p : ℝ) * a + (1 - (p : ℝ)) * b =
        Real.log ((2 : ℝ) ^ a + (2 : ℝ) ^ b) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2a : (0 : ℝ) < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have h2b : (0 : ℝ) < (2 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num) b
  set S : ℝ := (2 : ℝ) ^ a + (2 : ℝ) ^ b with hS_def
  have hS : 0 < S := by positivity
  have hp0 : 0 ≤ (2 : ℝ) ^ a / S := by positivity
  have hp1 : (2 : ℝ) ^ a / S ≤ 1 := (div_le_one hS).2 (by linarith)
  refine ⟨⟨(2 : ℝ) ^ a / S, hp0, hp1⟩, ?_⟩
  rw [tpe_binaryEntropy_eq]
  have h1mp : 1 - (2 : ℝ) ^ a / S = (2 : ℝ) ^ b / S := by
    field_simp [ne_of_gt hS]; rw [hS_def]; ring
  rw [h1mp]
  rw [Real.log_div (ne_of_gt h2a) (ne_of_gt hS), Real.log_div (ne_of_gt h2b) (ne_of_gt hS),
      Real.log_rpow (by norm_num) a, Real.log_rpow (by norm_num) b]
  field_simp [ne_of_gt hlog2, ne_of_gt hS]
  rw [hS_def]; ring

theorem target_1 :
    ∀ a b : ℝ,
      (⨆ p : Set.Icc (0 : ℝ) 1, binaryEntropy p + (p : ℝ) * a + (1 - (p : ℝ)) * b) =
        Real.log ((2 : ℝ) ^ a + (2 : ℝ) ^ b) / Real.log 2 := by
  intro a b
  apply le_antisymm
  · apply ciSup_le
    intro p
    exact tpe_log_sum_exp_le a b p.1 p.2.1 p.2.2
  · obtain ⟨p, hp⟩ := tpe_log_sum_exp_attain a b
    rw [← hp]
    refine le_ciSup (f := fun q : Set.Icc (0 : ℝ) 1 =>
      binaryEntropy q + (q : ℝ) * a + (1 - (q : ℝ)) * b) ?_ p
    refine ⟨Real.log ((2 : ℝ) ^ a + (2 : ℝ) ^ b) / Real.log 2, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact tpe_log_sum_exp_le a b q.1 q.2.1 q.2.2

lemma tpe_shannonEntropy_two_lt_one (p : Fin 2 → ℝ)
    (hp : ∀ j, 0 < p j) (hsum : ∑ j, p j = 1) (hne : p 0 ≠ 1 / 2) :
    shannonEntropy p < 1 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hp0 : 0 < p 0 := hp 0
  have hp1 : 0 < p 1 := hp 1
  have h01 : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
  unfold shannonEntropy
  rw [Fin.sum_univ_two]
  rw [show -(p 0 * Real.log (p 0) / Real.log 2 + p 1 * Real.log (p 1) / Real.log 2) =
      -(p 0 * Real.log (p 0) + p 1 * Real.log (p 1)) / Real.log 2 by ring]
  rw [div_lt_one hlog2]
  have hne0 : 1 / (2 * p 0) ≠ 1 := by
    intro h
    have : 2 * p 0 = 1 := by
      have hp0ne : 2 * p 0 ≠ 0 := by positivity
      have := (div_eq_one_iff_eq hp0ne).1 h
      linarith
    exact hne (by linarith)
  have h1 : Real.log (1 / (2 * p 0)) < 1 / (2 * p 0) - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) hne0
  have h2 : Real.log (1 / (2 * p 1)) ≤ 1 / (2 * p 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h1' : Real.log (1 / (2 * p 0)) = -Real.log 2 - Real.log (p 0) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp0)]; ring
  have h2' : Real.log (1 / (2 * p 1)) = -Real.log 2 - Real.log (p 1) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp1)]; ring
  have hm1 : p 0 * (-Real.log 2 - Real.log (p 0)) < p 0 * (1 / (2 * p 0) - 1) := by
    rw [← h1']; exact mul_lt_mul_of_pos_left h1 hp0
  have hm2 : p 1 * (-Real.log 2 - Real.log (p 1)) ≤ p 1 * (1 / (2 * p 1) - 1) := by
    rw [← h2']; exact mul_le_mul_of_nonneg_left h2 (le_of_lt hp1)
  have hrhs : p 0 * (1 / (2 * p 0) - 1) + p 1 * (1 / (2 * p 1) - 1) = 0 := by
    have hp0ne : p 0 ≠ 0 := ne_of_gt hp0
    have hp1ne : p 1 ≠ 0 := ne_of_gt hp1
    field_simp [hp0ne, hp1ne]
    linarith
  nlinarith

theorem target_2 :
    ∀ (P : PriceSystem 3 2 (fun _ => 2))
      (x : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (p : Fin 2 → ℝ),
      (∀ j, 0 < p j) → (∑ j, p j = 1) → p 0 ≠ 1 / 2 →
      shannonEntropy p < 1 ∧
      P.H (weightedDiagonal 3 2 p) x = P.H (diagonal 3 2) x := by
  intro P x p hp hsum hne
  refine ⟨tpe_shannonEntropy_two_lt_one p hp hsum hne, ?_⟩
  let c : ∀ s : Fin 3, Fin 2 → ℂ := fun s j => if s = 0 then (Real.sqrt (p j) : ℂ) else 1
  have hc : ∀ s j, c s j ≠ 0 := by
    intro s j
    dsimp only [c]
    split_ifs
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hp j)))
    · exact one_ne_zero
  have heq : weightedDiagonal 3 2 p = fun idx => (∏ s, c s (idx s)) * diagonal 3 2 idx := by
    funext idx
    unfold weightedDiagonal diagonal
    have hprod : (∏ s : Fin 3, c s (idx s)) = (Real.sqrt (p (idx 0)) : ℂ) := by
      rw [Fin.prod_univ_three]
      simp only [c, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        Fin.reduceEq, mul_one]
    rw [hprod]
    split_ifs <;> ring
  rw [heq]
  exact P.invariant_diagonal_rescale (diagonal 3 2) x c hc

lemma tpe_localFilterAct_one {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    localFilterAct (fun s => (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ)) T = T := by
  funext idx
  unfold localFilterAct
  rw [Finset.sum_eq_single idx]
  · simp [Matrix.one_apply]
  · intro j _ hne
    have : ∃ s, idx s ≠ j s := by
      by_contra h
      push Not at h
      exact hne (funext fun s => (h s).symm)
    obtain ⟨s, hs⟩ := this
    have hprod : (∏ t : Fin 4, (1 : Matrix (Fin (dim t)) (Fin (dim t)) ℂ) (idx t) (j t)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      simp [Matrix.one_apply, hs]
    rw [hprod, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ idx) h

lemma tpe_localFilterAct_mul {dim : Fin 4 → ℕ}
    (B A : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (T : Tensor 4 dim) :
    localFilterAct B (localFilterAct A T) = localFilterAct (fun s => B s * A s) T := by
  funext idx
  unfold localFilterAct
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmul : ∀ s : Fin 4, (B s * A s) (idx s) (k s) =
      ∑ l : Fin (dim s), B s (idx s) l * A s l (k s) := fun s => Matrix.mul_apply
  simp_rw [hmul, Fintype.prod_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem target_3 : True := trivial

lemma c2_entropy_nonneg {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    0 ≤ -∑ i, w i * Real.log (w i) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ i ∈ (Finset.univ : Finset α), w i * Real.log (w i) / Real.log 2 ≤ 0 := by
    intro i _
    have hle1 : w i ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
    have hmul : w i * Real.log (w i) ≤ 0 := by
      by_cases hwi : w i = 0
      · simp [hwi]
      · exact mul_nonpos_of_nonneg_of_nonpos (hw i) (Real.log_nonpos (hw i) hle1)
    exact div_nonpos_of_nonpos_of_nonneg hmul (le_of_lt hlog2)
  have hle0 : ∑ i : α, w i * Real.log (w i) / Real.log 2 ≤ 0 :=
    Finset.sum_nonpos hterm
  linarith

lemma c2_entropy_le_log_card {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (S : Finset α) (hsupp : ∀ i, i ∉ S → w i = 0) (hS : S.Nonempty) :
    (-∑ i, w i * Real.log (w i) / Real.log 2) ≤ Real.log (S.card : ℝ) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hcne : (S.card : ℝ) ≠ 0 := ne_of_gt hcpos
  have hsumS : ∑ i ∈ S, w i = 1 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hsupp i hi)
  have hsum_log : ∑ i, w i * Real.log (w i) = ∑ i ∈ S, w i * Real.log (w i) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hsupp i hi])
  have hpt : ∀ i ∈ S, w i - 1 / (S.card : ℝ) ≤ w i * (Real.log (w i) + Real.log (S.card : ℝ)) := by
    intro i _
    by_cases hwi : w i = 0
    · simp only [hwi, zero_sub, zero_mul]
      have : (0 : ℝ) < 1 / (S.card : ℝ) := by positivity
      linarith
    · have hpos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hwi)
      have harg : (0 : ℝ) < 1 / ((S.card : ℝ) * w i) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      rw [one_div, Real.log_inv, Real.log_mul hcne hwi] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have hsimp : w i * ((S.card : ℝ) * w i)⁻¹ = 1 / (S.card : ℝ) := by
        field_simp [hcne, hwi]
      nlinarith
  have htot := Finset.sum_le_sum hpt
  have hlhs : ∑ i ∈ S, (w i - 1 / (S.card : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsumS, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcne]
    ring
  have hrhs : ∑ i ∈ S, w i * (Real.log (w i) + Real.log (S.card : ℝ)) =
      (∑ i ∈ S, w i * Real.log (w i)) + Real.log (S.card : ℝ) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsumS, one_mul]
  rw [hlhs, hrhs] at htot
  have hrew : (-∑ i, w i * Real.log (w i) / Real.log 2) =
      -(∑ i ∈ S, w i * Real.log (w i)) / Real.log 2 := by
    rw [← Finset.sum_div, hsum_log, neg_div]
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2)

lemma c2_entropy_tensor_prod {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ) (hsp : ∑ a, p a = 1) (hsq : ∑ b, q b = 1) :
    (-∑ x : α × β, (p x.1 * q x.2) * Real.log (p x.1 * q x.2) / Real.log 2) =
      (-∑ a, p a * Real.log (p a) / Real.log 2) +
      (-∑ b, q b * Real.log (q b) / Real.log 2) := by
  have hpt : ∀ a b,
      (p a * q b) * Real.log (p a * q b) =
        (p a * Real.log (p a)) * q b + p a * (q b * Real.log (q b)) := by
    intro a b
    by_cases ha : p a = 0
    · simp [ha]
    · by_cases hb : q b = 0
      · simp [hb]
      · rw [Real.log_mul ha hb]
        ring
  have hsum : ∑ x : α × β, (p x.1 * q x.2) * Real.log (p x.1 * q x.2) =
      (∑ a, p a * Real.log (p a)) + (∑ b, q b * Real.log (q b)) := by
    rw [Fintype.sum_prod_type]
    simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsp, hsq,
      mul_one, one_mul]
  simp only [← Finset.sum_div, hsum]
  ring

lemma c2_tensorNormSq_nonneg {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) :
    0 ≤ tensorNormSq T := by
  unfold tensorNormSq
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma c2_tensorNormSq_eq_zero_iff {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) :
    tensorNormSq T = 0 ↔ T = 0 := by
  unfold tensorNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    funext idx
    have hi := h idx (Finset.mem_univ idx)
    have hnorm : ‖T idx‖ = 0 := by nlinarith
    exact norm_eq_zero.mp hnorm
  · intro h idx _
    simp [h]

lemma c2_tensorNormSq_pos {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) (hT : T ≠ 0) :
    0 < tensorNormSq T :=
  lt_of_le_of_ne (c2_tensorNormSq_nonneg T) (Ne.symm (mt (c2_tensorNormSq_eq_zero_iff T).mp hT))

lemma c2_normalizeTensor_normSq {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) (hT : T ≠ 0) :
    tensorNormSq (normalizeTensor T) = 1 := by
  have hpos : 0 < tensorNormSq T := c2_tensorNormSq_pos T hT
  have hsq : Real.sqrt (tensorNormSq T) ^ 2 = tensorNormSq T := Real.sq_sqrt (le_of_lt hpos)
  change ∑ idx, ‖T idx / (Real.sqrt (tensorNormSq T) : ℂ)‖ ^ 2 = 1
  have hterm : ∀ idx,
      ‖T idx / (Real.sqrt (tensorNormSq T) : ℂ)‖ ^ 2 =
        ‖T idx‖ ^ 2 / tensorNormSq T := by
    intro idx
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hsq]
  simp_rw [hterm]
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hpos)

def c2_combineIdx_equiv {n : ℕ} {dim : Fin n → ℕ} (L : Finset (Fin n)) :
    ((∀ s : {s : Fin n // s ∈ L}, Fin (dim s.1)) ×
      (∀ s : {s : Fin n // s ∉ L}, Fin (dim s.1))) ≃
      (∀ s : Fin n, Fin (dim s)) where
  toFun p := combineIdx L p.1 p.2
  invFun idx := (fun s => idx s.1, fun s => idx s.1)
  left_inv p := Prod.ext
    (funext fun ⟨s, hs⟩ => by simp only [combineIdx, hs, ↓reduceDIte])
    (funext fun ⟨s, hs⟩ => by simp only [combineIdx, hs, ↓reduceDIte])
  right_inv idx := funext fun s => by
    by_cases hs : s ∈ L
    · simp only [combineIdx, hs, ↓reduceDIte]
    · simp only [combineIdx, hs, ↓reduceDIte]

lemma c2_squareCroftonPrice_bddAbove_of_forall {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (M : ℝ)
    (hM : ∀ C : (∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ),
      localInvertible C → squareCroftonEntropy (localFilterAct C T) ≤ M) :
    BddAbove { v : ℝ | ∃ C : (∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ),
      localInvertible C ∧ v = squareCroftonEntropy (localFilterAct C T) } := by
  refine ⟨M, ?_⟩
  rintro v ⟨C, hC, rfl⟩
  exact hM C hC

lemma c2_squareCroftonPrice_le_of_forall {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (M : ℝ)
    (hM : ∀ C : (∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ),
      localInvertible C → squareCroftonEntropy (localFilterAct C T) ≤ M) :
    squareCroftonSup T ≤ M := by
  refine csSup_le ?_ ?_
  · exact ⟨squareCroftonEntropy T,
      fun s => (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ),
      fun _ => isUnit_one, by rw [tpe_localFilterAct_one]⟩
  · rintro v ⟨C, hC, rfl⟩
    exact hM C hC

lemma c2_squareCroftonEntropy_le_price_of_bddAbove {dim : Fin 4 → ℕ} (T : Tensor 4 dim)
    (hbdd : BddAbove { v : ℝ | ∃ C : (∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ),
      localInvertible C ∧ v = squareCroftonEntropy (localFilterAct C T) }) :
    squareCroftonEntropy T ≤ squareCroftonSup T := by
  refine le_csSup hbdd ?_
  exact ⟨fun s => (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ),
    fun _ => isUnit_one, by rw [tpe_localFilterAct_one]⟩

lemma c2_tensorNormSq_smul {n : ℕ} {dim : Fin n → ℕ} (c : ℂ) (T : Tensor n dim) :
    tensorNormSq (fun idx => c * T idx) = ‖c‖ ^ 2 * tensorNormSq T := by
  unfold tensorNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  rw [norm_mul, mul_pow]

lemma c2_normalizeTensor_pos_smul {n : ℕ} {dim : Fin n → ℕ} (r : ℝ) (hr : 0 < r)
    (T : Tensor n dim) :
    normalizeTensor (fun idx => (r : ℂ) * T idx) = normalizeTensor T := by
  funext idx
  change ((r : ℂ) * T idx) / (Real.sqrt (tensorNormSq (fun j => (r : ℂ) * T j)) : ℂ) =
    T idx / (Real.sqrt (tensorNormSq T) : ℂ)
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  rw [c2_tensorNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr),
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (le_of_lt hr), Complex.ofReal_mul]
  exact mul_div_mul_left (T idx) (Real.sqrt (tensorNormSq T) : ℂ) hrne

lemma c2_entropy_eq_log_card_of_uniform {α : Type*} [Fintype α] (w : α → ℝ)
    (S : Finset α) (hS : S.Nonempty)
    (hin : ∀ i ∈ S, w i = 1 / (S.card : ℝ))
    (hout : ∀ i, i ∉ S → w i = 0) :
    (-∑ i, w i * Real.log (w i) / Real.log 2) = Real.log (S.card : ℝ) / Real.log 2 := by
  have hcpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hcne : (S.card : ℝ) ≠ 0 := ne_of_gt hcpos
  have hsub : ∑ i, w i * Real.log (w i) / Real.log 2 =
      ∑ i ∈ S, w i * Real.log (w i) / Real.log 2 := by
    symm
    exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hout i hi])
  rw [hsub]
  have hcongr : ∑ i ∈ S, w i * Real.log (w i) / Real.log 2 =
      ∑ _i ∈ S, (1 / (S.card : ℝ)) * Real.log (1 / (S.card : ℝ)) / Real.log 2 := by
    refine Finset.sum_congr rfl (fun i hi => by rw [hin i hi])
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, one_div, Real.log_inv]
  field_simp [hcne]

lemma c2_squareCroftonPrice_diagonal_of_bounds (q : ℕ)
    (hdiag : squareCroftonEntropy (diagonal 4 q) = 2 * Real.log (q : ℝ) / Real.log 2)
    (hub : ∀ C : (∀ _s : Fin 4, Matrix (Fin q) (Fin q) ℂ),
      localInvertible C →
      squareCroftonEntropy (localFilterAct C (diagonal 4 q)) ≤ 2 * Real.log (q : ℝ) / Real.log 2) :
    squareCroftonSup (diagonal 4 q) = 2 * Real.log (q : ℝ) / Real.log 2 := by
  apply le_antisymm
  · exact c2_squareCroftonPrice_le_of_forall (diagonal 4 q) _ hub
  · rw [← hdiag]
    exact c2_squareCroftonEntropy_le_price_of_bddAbove (diagonal 4 q)
      (c2_squareCroftonPrice_bddAbove_of_forall (diagonal 4 q) _ hub)

lemma c2_squareCroftonPrice_mono_of_inv_approx {dim : Fin 4 → ℕ} (T : Tensor 4 dim)
    (A : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hbdd : BddAbove { v : ℝ | ∃ C : (∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ),
      localInvertible C ∧ v = squareCroftonEntropy (localFilterAct C T) })
    (happrox : ∀ B : (∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ),
      localInvertible B →
      ∃ M : ℕ → (∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ),
        (∀ k, localInvertible (M k)) ∧
        Filter.Tendsto (fun k => squareCroftonEntropy (localFilterAct (M k) T))
          Filter.atTop (nhds (squareCroftonEntropy (localFilterAct (fun s => B s * A s) T)))) :
    squareCroftonSup (localFilterAct A T) ≤ squareCroftonSup T := by
  refine c2_squareCroftonPrice_le_of_forall (localFilterAct A T) (squareCroftonSup T) ?_
  intro B hB
  rcases happrox B hB with ⟨M, hMinv, hMlim⟩
  rw [tpe_localFilterAct_mul]
  refine le_of_tendsto hMlim (Filter.Eventually.of_forall fun k => ?_)
  exact le_csSup hbdd ⟨M k, hMinv k, rfl⟩

def c2_kron {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
  Matrix.of fun i j =>
    A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

lemma c2_kron_mul {m n : ℕ}
    (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    c2_kron A₁ B₁ * c2_kron A₂ B₂ = c2_kron (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  simp only [Matrix.mul_apply, c2_kron, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hfactor : ∀ a : Fin m,
      ∑ b : Fin n,
        (A₁ (finProdFinEquiv.symm i).1 a * B₁ (finProdFinEquiv.symm i).2 b) *
        (A₂ a (finProdFinEquiv.symm j).1 * B₂ b (finProdFinEquiv.symm j).2) =
      (A₁ (finProdFinEquiv.symm i).1 a * A₂ a (finProdFinEquiv.symm j).1) *
        ∑ b : Fin n, B₁ (finProdFinEquiv.symm i).2 b * B₂ b (finProdFinEquiv.symm j).2 := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  simp only [hfactor, ← Finset.sum_mul]

lemma c2_exists_shift_not_mem_multiset (s : Multiset ℂ) :
    ∃ K : ℕ, ∀ k : ℕ, (1 : ℂ) / ((k + K + 1 : ℕ) : ℂ) ∉ s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @cons a s ih =>
    rcases ih with ⟨K, hK⟩
    by_cases ha : ∃ m : ℕ, (1 : ℂ) / ((m + 1 : ℕ) : ℂ) = a
    · rcases ha with ⟨m, hm⟩
      refine ⟨max K (m + 1), fun k hmem => ?_⟩
      rcases Multiset.mem_cons.mp hmem with heq | hmem'
      · rw [← hm] at heq
        have hcross : ((k + max K (m + 1) + 1 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
          have h1 := congrArg Inv.inv heq
          simpa only [one_div, inv_inv] using h1
        have hnat : k + max K (m + 1) + 1 = m + 1 := Nat.cast_injective hcross
        omega
      · have hrew : k + max K (m + 1) + 1 = (k + (max K (m + 1) - K)) + K + 1 := by omega
        rw [hrew] at hmem'
        exact hK (k + (max K (m + 1) - K)) hmem'
    · refine ⟨K, fun k hmem => ?_⟩
      rcases Multiset.mem_cons.mp hmem with heq | hmem'
      · exact ha ⟨k + K, heq⟩
      · exact hK k hmem'

lemma c2_tendsto_inv_nat_add_one (K : ℕ) :
    Filter.Tendsto (fun k : ℕ => (1 : ℂ) / ((k + K + 1 : ℕ) : ℂ)) Filter.atTop (nhds (0 : ℂ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_zero_right, norm_div, norm_one]
  have hcast : ((k + K + 1 : ℕ) : ℂ) = (((k + K + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hpos : (0 : ℝ) < ((k + K + 1 : ℕ) : ℝ) := by positivity
  have hgt : 1 / ε < ((k + K + 1 : ℕ) : ℝ) := by
    have hk' : (N : ℝ) ≤ ((k + K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ k + K + 1)
    linarith
  rw [div_lt_iff₀ hpos]
  have hmul := (div_lt_iff₀ hε).mp hgt
  linarith

lemma c3_kron_one {m n : ℕ} :
    c2_kron (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  simp only [c2_kron, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
  · simp only [hij, ↓reduceIte]
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
        intro h2
        exact hij (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
      simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

lemma c3_exists_shift_isUnit {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    ∃ K : ℕ, ∀ k : ℕ, IsUnit (M + ((1 : ℂ) / ((k + K + 1 : ℕ) : ℂ)) • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  have hne : (-M).charpoly ≠ 0 := (Matrix.charpoly_monic (-M)).ne_zero
  obtain ⟨K, hK⟩ := c2_exists_shift_not_mem_multiset (-M).charpoly.roots
  refine ⟨K, fun k => ?_⟩
  set c : ℂ := (1 : ℂ) / ((k + K + 1 : ℕ) : ℂ)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have heval : ∀ p : Polynomial ℂ, Polynomial.evalRingHom c p = Polynomial.eval c p := fun _ => rfl
  have hmap : (Polynomial.evalRingHom c).mapMatrix (-M).charmatrix =
      M + c • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply,
      Matrix.diagonal_apply, smul_eq_mul, heval]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    · simp only [hij, ↓reduceIte, mul_zero, add_zero, Polynomial.eval_sub, Polynomial.eval_zero,
        Polynomial.eval_C]
      ring
  have hdet : (M + c • (1 : Matrix (Fin m) (Fin m) ℂ)).det = (-M).charpoly.eval c := by
    rw [← hmap, ← RingHom.map_det]
    rfl
  rw [hdet]
  intro hroot
  exact hK k ((Polynomial.mem_roots hne).2 hroot)

lemma c3_exists_localInvertible_shift {n : ℕ} {dim : Fin n → ℕ}
    (A : ∀ s : Fin n, Matrix (Fin (dim s)) (Fin (dim s)) ℂ) :
    ∃ K : ℕ, ∀ k : ℕ,
      localInvertible (fun s => A s + ((1 : ℂ) / ((k + K + 1 : ℕ) : ℂ)) • (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ)) := by
  choose Kf hKf using fun s => c3_exists_shift_isUnit (A s)
  refine ⟨Finset.univ.sup Kf, fun k s => ?_⟩
  have hle : Kf s ≤ Finset.univ.sup Kf := Finset.le_sup (Finset.mem_univ s)
  have heq : k + Finset.univ.sup Kf + 1 = (k + (Finset.univ.sup Kf - Kf s)) + Kf s + 1 := by omega
  rw [heq]
  exact hKf s (k + (Finset.univ.sup Kf - Kf s))

lemma c3_reducedDensityMatrix_trace {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (hT : T ≠ 0) (L : Finset (Fin n)) :
    (reducedDensityMatrix T L).trace = 1 := by
  have hsum :
      (∑ a : (s : L) → Fin (dim s.1), reducedDensityMatrix T L a a) =
      ((tensorNormSq (normalizeTensor T) : ℝ) : ℂ) := by
    simp only [reducedDensityMatrix, tensorNormSq, Complex.ofReal_sum]
    rw [← Fintype.sum_prod_type']
    rw [← (c2_combineIdx_equiv L).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    change normalizeTensor T (combineIdx L p.1 p.2) *
        starRingEnd ℂ (normalizeTensor T (combineIdx L p.1 p.2)) =
      ((‖normalizeTensor T (combineIdx L p.1 p.2)‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change ∑ a : (s : L) → Fin (dim s.1), reducedDensityMatrix T L a a = 1
  rw [hsum, c2_normalizeTensor_normSq T hT, Complex.ofReal_one]

lemma c3_reducedDensityMatrix_eigenvalues_nonneg {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n))
    (i : (s : L) → Fin (dim s.1)) :
    0 ≤ (reducedDensityMatrix_isHermitian T L).eigenvalues i := by
  set hH := reducedDensityMatrix_isHermitian T L
  set v : ((s : L) → Fin (dim s.1)) → ℂ := (hH.eigenvectorBasis i).ofLp
  rw [hH.eigenvalues_eq i]
  have hdot :
      star v ⬝ᵥ (reducedDensityMatrix T L).mulVec v =
      ∑ b : (s : {s : Fin n // s ∉ L}) → Fin (dim s.1),
        ((‖∑ a : (s : L) → Fin (dim s.1),
          star (v a) * normalizeTensor T (combineIdx L a b)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, reducedDensityMatrix, Pi.star_apply]
    calc
      ∑ a₁, star (v a₁) * ∑ a₂, (∑ b, normalizeTensor T (combineIdx L a₁ b) *
          star (normalizeTensor T (combineIdx L a₂ b))) * v a₂
        = ∑ a₁, ∑ a₂, ∑ b, (star (v a₁) * normalizeTensor T (combineIdx L a₁ b)) *
            star (star (v a₂) * normalizeTensor T (combineIdx L a₂ b)) := by
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [star_mul', star_star]
            ring
      _ = ∑ a₁, ∑ b, ∑ a₂, (star (v a₁) * normalizeTensor T (combineIdx L a₁ b)) *
            star (star (v a₂) * normalizeTensor T (combineIdx L a₂ b)) := by
            refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      _ = ∑ b, ∑ a₁, ∑ a₂, (star (v a₁) * normalizeTensor T (combineIdx L a₁ b)) *
            star (star (v a₂) * normalizeTensor T (combineIdx L a₂ b)) :=
            Finset.sum_comm
      _ = ∑ b, (∑ a₁, star (v a₁) * normalizeTensor T (combineIdx L a₁ b)) *
            star (∑ a₂, star (v a₂) * normalizeTensor T (combineIdx L a₂ b)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ b, ((‖∑ a, star (v a) * normalizeTensor T (combineIdx L a b)‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            change _ * starRingEnd ℂ _ = _
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change 0 ≤ Complex.re (star v ⬝ᵥ (reducedDensityMatrix T L).mulVec v)
  rw [hdot, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun b _ => sq_nonneg _

lemma c3_reducedDensityMatrix_eigenvalues_sum {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (hT : T ≠ 0) (L : Finset (Fin n)) :
    ∑ i, (reducedDensityMatrix_isHermitian T L).eigenvalues i = 1 := by
  have htr := (reducedDensityMatrix_isHermitian T L).trace_eq_sum_eigenvalues
  rw [c3_reducedDensityMatrix_trace T hT L] at htr
  have hre := congr_arg Complex.re htr.symm
  simpa using hre

lemma c3_cutEntropy_zero {n : ℕ} {dim : Fin n → ℕ} (L : Finset (Fin n)) :
    cutEntropy (0 : Tensor n dim) L = 0 := by
  have hrho : reducedDensityMatrix (0 : Tensor n dim) L = 0 := by
    ext a₁ a₂
    simp only [reducedDensityMatrix, normalizeTensor, Pi.zero_apply, zero_div, zero_mul,
      Finset.sum_const_zero, Matrix.zero_apply]
  have hev : ∀ i, (reducedDensityMatrix_isHermitian (0 : Tensor n dim) L).eigenvalues i = 0 := by
    intro i
    rw [(reducedDensityMatrix_isHermitian (0 : Tensor n dim) L).eigenvalues_eq i]
    have hmv : ∀ v, (reducedDensityMatrix (0 : Tensor n dim) L).mulVec v = 0 := fun v => by
      rw [hrho, Matrix.zero_mulVec]
    rw [hmv, dotProduct_zero, map_zero]
  simp only [cutEntropy, hev, zero_mul, zero_div, Finset.sum_const_zero, neg_zero]

lemma c3_cutEntropy_nonneg {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) :
    0 ≤ cutEntropy T L := by
  by_cases hT : T = 0
  · subst hT; rw [c3_cutEntropy_zero]
  · exact c2_entropy_nonneg _ (c3_reducedDensityMatrix_eigenvalues_nonneg T L)
      (c3_reducedDensityMatrix_eigenvalues_sum T hT L)

lemma c3_cutEntropy_le_log_support_card {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (hT : T ≠ 0) (L : Finset (Fin n)) (r : ℕ)
    (hcard : (Finset.univ.filter (fun i =>
      0 < (reducedDensityMatrix_isHermitian T L).eigenvalues i)).card ≤ r) :
    cutEntropy T L ≤ Real.log (r : ℝ) / Real.log 2 := by
  set ev := (reducedDensityMatrix_isHermitian T L).eigenvalues
  set S := Finset.univ.filter (fun i => 0 < ev i)
  have hnn : ∀ i, 0 ≤ ev i := c3_reducedDensityMatrix_eigenvalues_nonneg T L
  have hsum : ∑ i, ev i = 1 := c3_reducedDensityMatrix_eigenvalues_sum T hT L
  have hsupp : ∀ i, i ∉ S → ev i = 0 := by
    intro i hi
    have hnot : ¬ (0 < ev i) := fun hpos => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hpos⟩)
    exact le_antisymm (not_lt.1 hnot) (hnn i)
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall : ∀ i, ev i = 0 := fun i => hsupp i (by rw [hne]; exact Finset.notMem_empty i)
    have h0 : ∑ i, ev i = 0 := Finset.sum_eq_zero (fun i _ => hall i)
    linarith
  have h1 : cutEntropy T L ≤ Real.log (S.card : ℝ) / Real.log 2 :=
    c2_entropy_le_log_card ev hnn hsum S hsupp hS
  have hposS : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.card_pos
  have hle : (S.card : ℝ) ≤ (r : ℝ) := Nat.cast_le.2 hcard
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  exact h1.trans (div_le_div_of_nonneg_right (Real.log_le_log hposS hle) hlog2.le)

lemma c3_hermitian_charpoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ)) := by
  have hspec := hA.spectral_theorem
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  set D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hAeq : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hspec
  have hUU : star U * U = 1 := hA.eigenvectorUnitary.2.1
  have hcp : A.charpoly = D.charpoly := by
    rw [hAeq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [hcp]
  rw [Matrix.charpoly, Matrix.charmatrix]
  have hm : Matrix.scalar ι Polynomial.X - Polynomial.C.mapMatrix D =
      Matrix.diagonal (fun i => Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.diagonal_apply, D, Function.comp_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rfl
    · simp only [hij, ↓reduceIte, map_zero, sub_zero]
  rw [hm, Matrix.det_diagonal]

lemma c3_sum_eigenvalues_eq_of_charpoly {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (d : κ → ℝ)
    (hcp : A.charpoly = ∏ k : κ, (Polynomial.X - Polynomial.C (d k : ℂ)))
    (f : ℝ → ℝ) :
    ∑ i : ι, f (hA.eigenvalues i) = ∑ k : κ, f (d k) := by
  have hprod :
      (∏ i : ι, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ))) =
      ∏ k : κ, (Polynomial.X - Polynomial.C (d k : ℂ)) := by
    rw [← c3_hermitian_charpoly_eq hA, hcp]
  have hroots := congr_arg Polynomial.roots hprod
  have hne1 : ∀ i ∈ (Finset.univ : Finset ι), Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ) ≠ 0 :=
    fun i _ => Polynomial.X_sub_C_ne_zero _
  have hne2 : ∀ k ∈ (Finset.univ : Finset κ), Polynomial.X - Polynomial.C (d k : ℂ) ≠ 0 :=
    fun k _ => Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 hne1),
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 hne2)] at hroots
  have hmap1 :
      (Finset.univ.val.bind fun i => (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ)).roots) =
      Finset.univ.val.map (fun i => (hA.eigenvalues i : ℂ)) := by
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hmap2 :
      (Finset.univ.val.bind fun k => (Polynomial.X - Polynomial.C (d k : ℂ)).roots) =
      Finset.univ.val.map (fun k => (d k : ℂ)) := by
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [hmap1, hmap2] at hroots
  have hre := congr_arg (Multiset.map (fun z : ℂ => f z.re)) hroots
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
  exact congr_arg Multiset.sum hre

lemma c3_cutEntropy_diagonal_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (d : ι → ℝ)
    (hdiag : A = Matrix.diagonal (fun i => (d i : ℂ))) :
    (-∑ i : ι, hA.eigenvalues i * Real.log (hA.eigenvalues i) / Real.log 2) =
      (-∑ i : ι, d i * Real.log (d i) / Real.log 2) := by
  have hcp : A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (d i : ℂ)) := by
    rw [hdiag, Matrix.charpoly, Matrix.charmatrix]
    have hm : Matrix.scalar ι Polynomial.X -
        Polynomial.C.mapMatrix (Matrix.diagonal (fun i => (d i : ℂ))) =
        Matrix.diagonal (fun i => Polynomial.X - Polynomial.C (d i : ℂ)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
      · simp only [hij, ↓reduceIte, map_zero, sub_zero]
    rw [hm, Matrix.det_diagonal]
  congr 1
  exact c3_sum_eigenvalues_eq_of_charpoly hA d hcp (fun x => x * Real.log x / Real.log 2)

lemma c3_hermitian_support_card_le_finrank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (W : Submodule ℂ (ι → ℂ)) (hW : ∀ v : ι → ℂ, A.mulVec v ∈ W) :
    (Finset.univ.filter (fun i => 0 < hA.eigenvalues i)).card ≤ Module.finrank ℂ W := by
  have hspec := hA.spectral_theorem
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  set D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hAeq : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hspec
  have hUU : star U * U = 1 := hA.eigenvectorUnitary.2.1
  let col : ι → (ι → ℂ) := fun i j => U j i
  have hcol_mul : ∀ i : ι, A.mulVec (col i) = (hA.eigenvalues i : ℂ) • col i := by
    intro i
    ext j
    have hAU : A * U = U * D := by
      rw [hAeq, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one]
    have h1 : A.mulVec (col i) j = (A * U) j i := rfl
    rw [h1, hAU]
    simp only [Matrix.mul_diagonal, D, Function.comp_apply, Pi.smul_apply, smul_eq_mul, col]
    change U j i * (hA.eigenvalues i : ℂ) = (hA.eigenvalues i : ℂ) * U j i
    ring
  have hli_col : LinearIndependent ℂ col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hUc : U.mulVec c = 0 := by
      ext j
      have hcj := congr_fun hc j
      simpa [Matrix.mulVec, dotProduct, col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hcj
    have hc0 : c = 0 := by
      calc
        c = (1 : Matrix ι ι ℂ).mulVec c := (Matrix.one_mulVec c).symm
        _ = (star U * U).mulVec c := by rw [hUU]
        _ = (star U).mulVec (U.mulVec c) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hUc, Matrix.mulVec_zero]
    exact congr_fun hc0 i
  set S : Finset ι := Finset.univ.filter (fun i => 0 < hA.eigenvalues i)
  have hmem : ∀ i : S, col i.1 ∈ W := by
    intro i
    have hpos : 0 < hA.eigenvalues i.1 := (Finset.mem_filter.1 i.2).2
    have hne : (hA.eigenvalues i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    have hsmul : ((hA.eigenvalues i.1 : ℂ)⁻¹) • A.mulVec (col i.1) = col i.1 := by
      rw [hcol_mul i.1, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [← hsmul]
    exact W.smul_mem _ (hW (col i.1))
  let g : S → W := fun i => ⟨col i.1, hmem i⟩
  have hli_g : LinearIndependent ℂ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval : ∑ k : S, c k • col k.1 = 0 := by
      have h0 := congr_arg Subtype.val hc
      simpa [g] using h0
    have hli_sub : LinearIndependent ℂ (fun k : S => col k.1) :=
      hli_col.comp Subtype.val Subtype.val_injective
    exact (Fintype.linearIndependent_iff.1 hli_sub) c hval i
  have hcard : Fintype.card S ≤ Module.finrank ℂ W := hli_g.fintype_card_le_finrank
  simpa [Fintype.card_coe] using hcard

lemma c3_hermitian_support_card_le_of_range_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {r : ℕ} (u : Fin r → (ι → ℂ))
    (hspan : ∀ v : ι → ℂ, ∃ c : Fin r → ℂ, (∑ k : Fin r, c k • u k) = A.mulVec v) :
    (Finset.univ.filter (fun i => 0 < hA.eigenvalues i)).card ≤ r := by
  let f : (Fin r → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun c => ∑ k : Fin r, c k • u k
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hW : ∀ v : ι → ℂ, A.mulVec v ∈ LinearMap.range f := fun v => hspan v
  have h1 := c3_hermitian_support_card_le_finrank hA (LinearMap.range f) hW
  have h2 : Module.finrank ℂ (LinearMap.range f) ≤ Module.finrank ℂ (Fin r → ℂ) :=
    LinearMap.finrank_range_le f
  rw [Module.finrank_fin_fun ℂ] at h2
  exact h1.trans h2

lemma c3_cutEntropy_le_log_of_range_span {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (hT : T ≠ 0) (L : Finset (Fin n)) {r : ℕ}
    (u : Fin r → (((s : L) → Fin (dim s.1)) → ℂ))
    (hspan : ∀ v : ((s : L) → Fin (dim s.1)) → ℂ,
      ∃ c : Fin r → ℂ, (∑ k : Fin r, c k • u k) = (reducedDensityMatrix T L).mulVec v) :
    cutEntropy T L ≤ Real.log (r : ℝ) / Real.log 2 :=
  c3_cutEntropy_le_log_support_card T hT L r
    (c3_hermitian_support_card_le_of_range_span (reducedDensityMatrix_isHermitian T L) u hspan)

lemma c3_kron_conjTranspose {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (c2_kron A B).conjTranspose = c2_kron A.conjTranspose B.conjTranspose := by
  ext i j
  simp only [c2_kron, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']

lemma c3_kron_charpoly {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (c2_kron A B).charpoly =
      ∏ p : Fin m × Fin n,
        (Polynomial.X - Polynomial.C ((hA.eigenvalues p.1 * hB.eigenvalues p.2 : ℝ) : ℂ)) := by
  have hspecA := hA.spectral_theorem
  have hspecB := hB.spectral_theorem
  set UA : Matrix (Fin m) (Fin m) ℂ := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  set DA : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  set UB : Matrix (Fin n) (Fin n) ℂ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  set DB : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)
  have hAeq : A = UA * DA * star UA := by
    simpa [UA, DA, Unitary.conjStarAlgAut_apply] using hspecA
  have hBeq : B = UB * DB * star UB := by
    simpa [UB, DB, Unitary.conjStarAlgAut_apply] using hspecB
  have hUUA : star UA * UA = 1 := hA.eigenvectorUnitary.2.1
  have hUUB : star UB * UB = 1 := hB.eigenvectorUnitary.2.1
  set U : Matrix (Fin (m * n)) (Fin (m * n)) ℂ := c2_kron UA UB
  set D : Matrix (Fin (m * n)) (Fin (m * n)) ℂ := c2_kron DA DB
  have hstarU : star U = c2_kron (star UA) (star UB) := c3_kron_conjTranspose UA UB
  have hABeq : c2_kron A B = U * D * star U := by
    rw [hAeq, hBeq, hstarU, c2_kron_mul, c2_kron_mul]
  have hUU : star U * U = 1 := by
    rw [hstarU, c2_kron_mul, hUUA, hUUB, c3_kron_one]
  have hcp : (c2_kron A B).charpoly = D.charpoly := by
    rw [hABeq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [hcp]
  have hDdiag : D = Matrix.diagonal (fun i : Fin (m * n) =>
      ((hA.eigenvalues (finProdFinEquiv.symm i).1 *
        hB.eigenvalues (finProdFinEquiv.symm i).2 : ℝ) : ℂ)) := by
    ext i j
    simp only [D, c2_kron, Matrix.of_apply, DA, DB, Matrix.diagonal_apply, Function.comp_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Complex.ofReal_mul]
      rfl
    · simp only [hij, ↓reduceIte]
      by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
          intro h2
          exact hij (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
        simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  rw [hDdiag, Matrix.charpoly, Matrix.charmatrix]
  have hm : Matrix.scalar (Fin (m * n)) Polynomial.X -
      Polynomial.C.mapMatrix (Matrix.diagonal (fun i : Fin (m * n) =>
        ((hA.eigenvalues (finProdFinEquiv.symm i).1 *
          hB.eigenvalues (finProdFinEquiv.symm i).2 : ℝ) : ℂ))) =
      Matrix.diagonal (fun i : Fin (m * n) =>
        Polynomial.X - Polynomial.C ((hA.eigenvalues (finProdFinEquiv.symm i).1 *
          hB.eigenvalues (finProdFinEquiv.symm i).2 : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
    · simp only [hij, ↓reduceIte, map_zero, sub_zero]
  rw [hm, Matrix.det_diagonal]
  exact Fintype.prod_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)

lemma c4_conj_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V D : Matrix ι ι ℂ) (hUV : U * V = 1) (hVU : V * U = 1) (n : ℕ) :
    (U * D * V) ^ n = U * D ^ n * V := by
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.mul_one, hUV]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    calc
      U * D ^ k * V * (U * D * V)
        = U * D ^ k * (V * U) * D * V := by simp only [Matrix.mul_assoc]
      _ = U * (D ^ k * D) * V := by rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma c4_aeval_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V D : Matrix ι ι ℂ) (hUV : U * V = 1) (hVU : V * U = 1) (Q : Polynomial ℂ) :
    Polynomial.aeval (U * D * V) Q = U * Polynomial.aeval D Q * V := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    rw [c4_conj_pow U V D hUV hVU n]

lemma c4_aeval_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (Q : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal v) Q = Matrix.diagonal (fun i => Q.eval (v i)) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq, Matrix.diagonal_add]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Matrix.diagonal_pow,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Pi.pow_apply, smul_eq_mul]
    split_ifs <;> simp

lemma c4_trace_aeval_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (P : Polynomial ℝ) :
    (Polynomial.aeval A (P.map Complex.ofRealHom)).trace =
      ∑ i : ι, ((P.eval (hA.eigenvalues i) : ℝ) : ℂ) := by
  have hspec := hA.spectral_theorem
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  set V : Matrix ι ι ℂ := star (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUV : U * V = 1 := by
    change (hA.eigenvectorUnitary : Matrix ι ι ℂ) * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1
    exact Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hVU : V * U = 1 := by
    change star (hA.eigenvectorUnitary : Matrix ι ι ℂ) * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1
    exact Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hAeq : A = U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * V := by
    simpa [U, V, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id] using hspec
  calc
    (Polynomial.aeval A (P.map Complex.ofRealHom)).trace
      = (Polynomial.aeval (U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * V)
          (P.map Complex.ofRealHom)).trace := by rw [← hAeq]
    _ = (U * Polynomial.aeval (Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)))
          (P.map Complex.ofRealHom) * V).trace := by rw [c4_aeval_conj U V _ hUV hVU]
    _ = (Matrix.diagonal (fun i => (P.map Complex.ofRealHom).eval ((hA.eigenvalues i : ℝ) : ℂ))).trace := by
          rw [c4_aeval_diagonal, Matrix.trace_mul_cycle, hVU, Matrix.one_mul]
    _ = ∑ i : ι, ((P.eval (hA.eigenvalues i) : ℝ) : ℂ) := by
          rw [Matrix.trace_diagonal]
          refine Finset.sum_congr rfl fun i _ => ?_
          simpa using (Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := P) (x := hA.eigenvalues i))

lemma c4_continuous_aeval_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Polynomial ℂ) :
    Continuous (fun A : Matrix ι ι ℂ => Polynomial.aeval A Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun A : Matrix ι ι ℂ => Polynomial.aeval A (p + q)) =
        fun A => Polynomial.aeval A p + Polynomial.aeval A q := by
      funext A
      exact map_add (Polynomial.aeval A) p q
    rw [h]
    exact continuous_add.comp (hp.prodMk hq)
  | monomial n a =>
    simp only [Polynomial.aeval_monomial]
    exact continuous_const.mul (continuous_pow n)

lemma c4_continuous_trace_re {ι : Type*} [Fintype ι] :
    Continuous (fun A : Matrix ι ι ℂ => (A.trace).re) := by
  have h : (fun A : Matrix ι ι ℂ => (A.trace).re) = fun A => ∑ i : ι, (A i i).re := by
    funext A
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [h]
  exact continuous_finsetSum _ fun i _ =>
    Complex.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))

lemma c4_hermitian_entropy_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Aseq : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ}
    (hAseq : ∀ k, (Aseq k).IsHermitian) (hA : A.IsHermitian)
    (h0seq : ∀ k i, 0 ≤ (hAseq k).eigenvalues i)
    (h1seq : ∀ k i, (hAseq k).eigenvalues i ≤ 1)
    (h0 : ∀ i, 0 ≤ hA.eigenvalues i)
    (h1 : ∀ i, hA.eigenvalues i ≤ 1)
    (hlim : Filter.Tendsto Aseq Filter.atTop (nhds A)) :
    Filter.Tendsto
      (fun k => -∑ i : ι, (hAseq k).eigenvalues i * Real.log ((hAseq k).eigenvalues i) / Real.log 2)
      Filter.atTop
      (nhds (-∑ i : ι, hA.eigenvalues i * Real.log (hA.eigenvalues i) / Real.log 2)) := by
  let f : ℝ → ℝ := fun x => -(x * Real.log x / Real.log 2)
  have hf : Continuous f := ((Real.continuous_mul_log).div_const (Real.log 2)).neg
  have hS : ∀ (M : Matrix ι ι ℂ) (hM : M.IsHermitian),
      (-∑ i : ι, hM.eigenvalues i * Real.log (hM.eigenvalues i) / Real.log 2) =
        ∑ i : ι, f (hM.eigenvalues i) := fun _ _ => by
    simp only [f, Finset.sum_neg_distrib]
  simp_rw [hS]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d : ℕ := Fintype.card ι
  let δ : ℝ := ε / (3 * ((d : ℝ) + 1))
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hδ : 0 < δ := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (0 : ℝ) 1 f hf.continuousOn δ hδ
  have hP' : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - P.eval x| < δ := fun x hx => by
    rw [abs_sub_comm]
    simpa only [Real.dist_eq] using hP x hx
  have htr : ∀ (M : Matrix ι ι ℂ) (hM : M.IsHermitian),
      ((Polynomial.aeval M (P.map Complex.ofRealHom)).trace).re =
        ∑ i : ι, P.eval (hM.eigenvalues i) := fun M hM => by
    rw [c4_trace_aeval_hermitian hM P, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hcont : Continuous (fun M : Matrix ι ι ℂ => ((Polynomial.aeval M (P.map Complex.ofRealHom)).trace).re) :=
    c4_continuous_trace_re.comp (c4_continuous_aeval_matrix (P.map Complex.ofRealHom))
  have hlim_tr : Filter.Tendsto
      (fun k => ∑ i : ι, P.eval ((hAseq k).eigenvalues i))
      Filter.atTop (nhds (∑ i : ι, P.eval (hA.eigenvalues i))) := by
    have h0' : Filter.Tendsto
        (fun k => ((Polynomial.aeval (Aseq k) (P.map Complex.ofRealHom)).trace).re)
        Filter.atTop
        (nhds (((Polynomial.aeval A (P.map Complex.ofRealHom)).trace).re)) :=
      (hcont.tendsto A).comp hlim
    have hfun : (fun k => ((Polynomial.aeval (Aseq k) (P.map Complex.ofRealHom)).trace).re) =
        fun k => ∑ i : ι, P.eval ((hAseq k).eigenvalues i) := by
      funext k
      exact htr (Aseq k) (hAseq k)
    rw [hfun, htr A hA] at h0'
    exact h0'
  have hev := (Metric.tendsto_nhds.mp hlim_tr) (ε / 3) (by linarith)
  filter_upwards [hev] with k hk
  rw [Real.dist_eq] at hk ⊢
  have herr_k : |(∑ i : ι, f ((hAseq k).eigenvalues i)) - (∑ i : ι, P.eval ((hAseq k).eigenvalues i))| ≤ (d : ℝ) * δ := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ i : ι, (f ((hAseq k).eigenvalues i) - P.eval ((hAseq k).eigenvalues i))|
        ≤ ∑ i : ι, |f ((hAseq k).eigenvalues i) - P.eval ((hAseq k).eigenvalues i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => le_of_lt (hP' _ ⟨h0seq k i, h1seq k i⟩)
      _ = (d : ℝ) * δ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d]
  have herr_A : |(∑ i : ι, f (hA.eigenvalues i)) - (∑ i : ι, P.eval (hA.eigenvalues i))| ≤ (d : ℝ) * δ := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ i : ι, (f (hA.eigenvalues i) - P.eval (hA.eigenvalues i))|
        ≤ ∑ i : ι, |f (hA.eigenvalues i) - P.eval (hA.eigenvalues i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => le_of_lt (hP' _ ⟨h0 i, h1 i⟩)
      _ = (d : ℝ) * δ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d]
  have hdδ : (d : ℝ) * δ < ε / 3 := by
    dsimp only [δ]
    have hlt : (d : ℝ) < (d : ℝ) + 1 := by linarith
    have hmul : (d : ℝ) * (ε / (3 * ((d : ℝ) + 1))) < ((d : ℝ) + 1) * (ε / (3 * ((d : ℝ) + 1))) :=
      mul_lt_mul_of_pos_right hlt hδ
    have heq : ((d : ℝ) + 1) * (ε / (3 * ((d : ℝ) + 1))) = ε / 3 := by
      field_simp
    linarith
  have htri :
      |(∑ i : ι, f ((hAseq k).eigenvalues i)) - (∑ i : ι, f (hA.eigenvalues i))| ≤
        |(∑ i : ι, f ((hAseq k).eigenvalues i)) - (∑ i : ι, P.eval ((hAseq k).eigenvalues i))| +
        |(∑ i : ι, P.eval ((hAseq k).eigenvalues i)) - (∑ i : ι, P.eval (hA.eigenvalues i))| +
        |(∑ i : ι, f (hA.eigenvalues i)) - (∑ i : ι, P.eval (hA.eigenvalues i))| := by
    have h1 := abs_sub_le
      (∑ i : ι, f ((hAseq k).eigenvalues i))
      (∑ i : ι, P.eval ((hAseq k).eigenvalues i))
      (∑ i : ι, f (hA.eigenvalues i))
    have h2 := abs_sub_le
      (∑ i : ι, P.eval ((hAseq k).eigenvalues i))
      (∑ i : ι, P.eval (hA.eigenvalues i))
      (∑ i : ι, f (hA.eigenvalues i))
    rw [abs_sub_comm (∑ i : ι, P.eval (hA.eigenvalues i))] at h2
    linarith
  linarith

lemma c4_reindex_isHermitian {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (Matrix.reindex e e A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have h := congr_fun (congr_fun hA (e.symm i)) (e.symm j)
  simpa only [Matrix.conjTranspose_apply] using h

lemma c4_reindex_sum_eigenvalues {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ i : κ, f ((c4_reindex_isHermitian e hA).eigenvalues i) = ∑ j : ι, f (hA.eigenvalues j) := by
  apply c3_sum_eigenvalues_eq_of_charpoly (c4_reindex_isHermitian e hA) hA.eigenvalues
  rw [Matrix.charpoly_reindex]
  exact c3_hermitian_charpoly_eq hA

lemma c4_reindex_kron_entropy {ι₁ ι₂ ι₁₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₁₂] [DecidableEq ι₁₂]
    {m n : ℕ} (e₁ : ι₁ ≃ Fin m) (e₂ : ι₂ ≃ Fin n) (e₁₂ : ι₁₂ ≃ Fin (m * n))
    {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₂ ι₂ ℂ} {C : Matrix ι₁₂ ι₁₂ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (hsA : ∑ a : ι₁, hA.eigenvalues a = 1) (hsB : ∑ b : ι₂, hB.eigenvalues b = 1)
    (hkron : Matrix.reindex e₁₂ e₁₂ C = c2_kron (Matrix.reindex e₁ e₁ A) (Matrix.reindex e₂ e₂ B)) :
    (-∑ i : ι₁₂, hC.eigenvalues i * Real.log (hC.eigenvalues i) / Real.log 2) =
    (-∑ a : ι₁, hA.eigenvalues a * Real.log (hA.eigenvalues a) / Real.log 2) +
    (-∑ b : ι₂, hB.eigenvalues b * Real.log (hB.eigenvalues b) / Real.log 2) := by
  let hA' := c4_reindex_isHermitian e₁ hA
  let hB' := c4_reindex_isHermitian e₂ hB
  let f : ℝ → ℝ := fun x => x * Real.log x / Real.log 2
  have hcpC : C.charpoly =
      ∏ p : Fin m × Fin n,
        (Polynomial.X - Polynomial.C ((hA'.eigenvalues p.1 * hB'.eigenvalues p.2 : ℝ) : ℂ)) := by
    rw [← Matrix.charpoly_reindex e₁₂ C, hkron]
    exact c3_kron_charpoly hA' hB'
  have hsumC : ∑ i : ι₁₂, f (hC.eigenvalues i) =
      ∑ p : Fin m × Fin n, f (hA'.eigenvalues p.1 * hB'.eigenvalues p.2) :=
    c3_sum_eigenvalues_eq_of_charpoly hC (fun p : Fin m × Fin n => hA'.eigenvalues p.1 * hB'.eigenvalues p.2) hcpC f
  have hsumA' : ∑ a : Fin m, hA'.eigenvalues a = 1 :=
    (c4_reindex_sum_eigenvalues e₁ hA (fun x => x)).trans hsA
  have hsumB' : ∑ b : Fin n, hB'.eigenvalues b = 1 :=
    (c4_reindex_sum_eigenvalues e₂ hB (fun x => x)).trans hsB
  have hsumAf : ∑ a : Fin m, f (hA'.eigenvalues a) = ∑ a : ι₁, f (hA.eigenvalues a) :=
    c4_reindex_sum_eigenvalues e₁ hA f
  have hsumBf : ∑ b : Fin n, f (hB'.eigenvalues b) = ∑ b : ι₂, f (hB.eigenvalues b) :=
    c4_reindex_sum_eigenvalues e₂ hB f
  have hent := c2_entropy_tensor_prod hA'.eigenvalues hB'.eigenvalues hsumA' hsumB'
  change -∑ i : ι₁₂, f (hC.eigenvalues i) = (-∑ a : ι₁, f (hA.eigenvalues a)) + (-∑ b : ι₂, f (hB.eigenvalues b))
  rw [hsumC, ← hsumAf, ← hsumBf]
  exact hent

lemma c4_localFilterAct_mul {n : ℕ} {dim : Fin n → ℕ}
    (B A : ∀ s : Fin n, Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (T : Tensor n dim) :
    localFilterAct (fun s => B s * A s) T = localFilterAct B (localFilterAct A T) := by
  funext idx
  simp only [localFilterAct, Matrix.mul_apply]
  trans ∑ j : (∀ s : Fin n, Fin (dim s)),
      (∑ k : (∀ s : Fin n, Fin (dim s)),
        (∏ s : Fin n, B s (idx s) (k s)) * (∏ s : Fin n, A s (k s) (j s))) * T j
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.prod_mul_distrib]
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

lemma c4_localFilterAct_continuous {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) :
    Continuous (fun A : (∀ s : Fin n, Matrix (Fin (dim s)) (Fin (dim s)) ℂ) => localFilterAct A T) := by
  rw [continuous_pi_iff]
  intro idx
  have h : (fun A : (∀ s : Fin n, Matrix (Fin (dim s)) (Fin (dim s)) ℂ) => localFilterAct A T idx) =
      fun A => ∑ j : (∀ s : Fin n, Fin (dim s)), (∏ s : Fin n, A s (idx s) (j s)) * T j := rfl
  rw [h]
  refine continuous_finsetSum _ fun j _ => ?_
  refine Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun s _ => ?_
  exact ((continuous_apply (j s)).comp ((continuous_apply (idx s)).comp (continuous_apply s)))

lemma c4_tensorNormSq_continuous {n : ℕ} {dim : Fin n → ℕ} :
    Continuous (fun T : Tensor n dim => tensorNormSq T) := by
  have h : (fun T : Tensor n dim => tensorNormSq T) = fun T => ∑ idx, ‖T idx‖ ^ 2 := rfl
  rw [h]
  refine continuous_finsetSum _ fun idx _ => ?_
  exact (continuous_norm.comp (continuous_apply idx)).pow 2

lemma c4_normalizeTensor_tendsto {n : ℕ} {dim : Fin n → ℕ}
    {Tseq : ℕ → Tensor n dim} {T0 : Tensor n dim}
    (hT0 : T0 ≠ 0) (hlim : Filter.Tendsto Tseq Filter.atTop (nhds T0))
    (x : ∀ s : Fin n, Fin (dim s)) :
    Filter.Tendsto (fun k => normalizeTensor (Tseq k) x) Filter.atTop (nhds (normalizeTensor T0 x)) := by
  have hnum : Filter.Tendsto (fun k => Tseq k x) Filter.atTop (nhds (T0 x)) :=
    (continuous_apply x).continuousAt.tendsto.comp hlim
  have hden_real : Filter.Tendsto (fun k => Real.sqrt (tensorNormSq (Tseq k))) Filter.atTop
      (nhds (Real.sqrt (tensorNormSq T0))) :=
    (Real.continuous_sqrt.comp c4_tensorNormSq_continuous).continuousAt.tendsto.comp hlim
  have hden : Filter.Tendsto (fun k => ((Real.sqrt (tensorNormSq (Tseq k)) : ℝ) : ℂ)) Filter.atTop
      (nhds ((Real.sqrt (tensorNormSq T0) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hden_real
  have hpos : 0 < Real.sqrt (tensorNormSq T0) := Real.sqrt_pos.mpr (c2_tensorNormSq_pos T0 hT0)
  have hne : ((Real.sqrt (tensorNormSq T0) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hpos
  exact hnum.div hden hne

lemma c4_reducedDensityMatrix_tendsto {n : ℕ} {dim : Fin n → ℕ}
    {Tseq : ℕ → Tensor n dim} {T0 : Tensor n dim}
    (hT0 : T0 ≠ 0) (hlim : Filter.Tendsto Tseq Filter.atTop (nhds T0)) (L : Finset (Fin n)) :
    Filter.Tendsto (fun k => reducedDensityMatrix (Tseq k) L) Filter.atTop
      (nhds (reducedDensityMatrix T0 L)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  change Filter.Tendsto
    (fun k => ∑ b ∈ (Finset.univ : Finset ((s : {s : Fin n // s ∉ L}) → Fin (dim s.1))),
      normalizeTensor (Tseq k) (combineIdx L i b) *
      star (normalizeTensor (Tseq k) (combineIdx L j b)))
    Filter.atTop
    (nhds (∑ b ∈ (Finset.univ : Finset ((s : {s : Fin n // s ∉ L}) → Fin (dim s.1))),
      normalizeTensor T0 (combineIdx L i b) *
      star (normalizeTensor T0 (combineIdx L j b))))
  have hterm : ∀ b : (s : {s : Fin n // s ∉ L}) → Fin (dim s.1),
      Filter.Tendsto
        (fun k => normalizeTensor (Tseq k) (combineIdx L i b) *
          star (normalizeTensor (Tseq k) (combineIdx L j b)))
        Filter.atTop
        (nhds (normalizeTensor T0 (combineIdx L i b) *
          star (normalizeTensor T0 (combineIdx L j b)))) := fun b =>
    (c4_normalizeTensor_tendsto hT0 hlim (combineIdx L i b)).mul
      (continuous_star.continuousAt.tendsto.comp (c4_normalizeTensor_tendsto hT0 hlim (combineIdx L j b)))
  suffices h : ∀ s : Finset ((s : {s : Fin n // s ∉ L}) → Fin (dim s.1)),
      Filter.Tendsto
        (fun k => ∑ b ∈ s, normalizeTensor (Tseq k) (combineIdx L i b) *
          star (normalizeTensor (Tseq k) (combineIdx L j b)))
        Filter.atTop
        (nhds (∑ b ∈ s, normalizeTensor T0 (combineIdx L i b) *
          star (normalizeTensor T0 (combineIdx L j b)))) from h Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  · intro a t ha ih
    simp only [Finset.sum_insert ha]
    exact (hterm a).add ih

lemma c4_reducedDensityMatrix_eigenvalues_le_one {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (hT : T ≠ 0) (L : Finset (Fin n))
    (i : (s : L) → Fin (dim s.1)) :
    (reducedDensityMatrix_isHermitian T L).eigenvalues i ≤ 1 := by
  calc
    (reducedDensityMatrix_isHermitian T L).eigenvalues i
      ≤ ∑ j, (reducedDensityMatrix_isHermitian T L).eigenvalues j :=
        Finset.single_le_sum (fun j _ => c3_reducedDensityMatrix_eigenvalues_nonneg T L j) (Finset.mem_univ i)
    _ = 1 := c3_reducedDensityMatrix_eigenvalues_sum T hT L

lemma c4_localFilterAct_diagonal (n q : ℕ) [NeZero n]
    (C : ∀ _s : Fin n, Matrix (Fin q) (Fin q) ℂ)
    (x : ∀ _s : Fin n, Fin q) :
    localFilterAct C (diagonal n q) x = ∑ k : Fin q, ∏ s : Fin n, C s (x s) k := by
  simp only [localFilterAct, diagonal]
  have hsplit :
      (∑ j : (∀ _s : Fin n, Fin q),
        (∏ s : Fin n, C s (x s) (j s)) * (if ∀ s t : Fin n, j s = j t then (1 : ℂ) else 0)) =
      ∑ j ∈ Finset.univ.filter (fun j : (∀ _s : Fin n, Fin q) => ∀ s t : Fin n, j s = j t),
        ∏ s : Fin n, C s (x s) (j s) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hsplit]
  symm
  refine Finset.sum_nbij (fun k : Fin q => fun (_s : Fin n) => k) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
  · intro k₁ _ k₂ _ h
    exact congr_fun h 0
  · intro j hj
    have hj' : ∀ s t : Fin n, j s = j t := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    refine ⟨j 0, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    funext s
    exact (hj' s 0).symm
  · intro k _
    rfl

lemma c4_prod_combineIdx {n : ℕ} {dim : Fin n → ℕ} (L : Finset (Fin n))
    (f : ∀ s : Fin n, Fin (dim s) → ℂ)
    (i : (s : L) → Fin (dim s.1)) (b : (s : {s : Fin n // s ∉ L}) → Fin (dim s.1)) :
    (∏ s : Fin n, f s (combineIdx L i b s)) =
      (∏ s : L, f s.1 (i s)) * (∏ s : {s : Fin n // s ∉ L}, f s.1 (b s)) := by
  have h1 := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun s => s ∈ L)
    (fun s => f s (combineIdx L i b s))).symm
  rw [h1]
  congr 1
  · symm
    refine Finset.prod_nbij (fun s : L => s.1) ?_ ?_ ?_ ?_
    · intro s _
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
    · intro s₁ _ s₂ _ h
      exact Subtype.ext h
    · intro s hs
      have hsL : s ∈ L := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
      exact ⟨⟨s, hsL⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro s _
      simp only [combineIdx, dite_eq_left s.2]
  · symm
    refine Finset.prod_nbij (fun s : {s : Fin n // s ∉ L} => s.1) ?_ ?_ ?_ ?_
    · intro s _
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
    · intro s₁ _ s₂ _ h
      exact Subtype.ext h
    · intro s hs
      have hsL : s ∉ L := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
      exact ⟨⟨s, hsL⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro s _
      simp only [combineIdx, dite_eq_right s.2]

lemma c4_cutEntropy_localFilterAct_diagonal_le (q : ℕ)
    (C : ∀ _s : Fin 4, Matrix (Fin q) (Fin q) ℂ)
    (hT : localFilterAct C (diagonal 4 q) ≠ 0) (L : Finset (Fin 4)) :
    cutEntropy (localFilterAct C (diagonal 4 q)) L ≤ Real.log (q : ℝ) / Real.log 2 := by
  let T := localFilterAct C (diagonal 4 q)
  let u : Fin q → (((s : L) → Fin q) → ℂ) := fun k i => ∏ s : L, C s.1 (i s) k
  let w : Fin q → (((s : {s : Fin 4 // s ∉ L}) → Fin q) → ℂ) :=
    fun k b => ∏ s : {s : Fin 4 // s ∉ L}, C s.1 (b s) k
  apply c3_cutEntropy_le_log_of_range_span T hT L u
  intro v
  refine ⟨fun k => ∑ j, ∑ b, (w k b / ((Real.sqrt (tensorNormSq T) : ℝ) : ℂ)) *
    star (normalizeTensor T (combineIdx L j b)) * v j, ?_⟩
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  change ∑ k : Fin q, (∑ j, ∑ b, (w k b / ((Real.sqrt (tensorNormSq T) : ℝ) : ℂ)) *
      star (normalizeTensor T (combineIdx L j b)) * v j) * u k i =
    ∑ j, (∑ b, normalizeTensor T (combineIdx L i b) *
      star (normalizeTensor T (combineIdx L j b))) * v j
  have hnorm : ∀ b, normalizeTensor T (combineIdx L i b) =
      ∑ k : Fin q, u k i * (w k b / ((Real.sqrt (tensorNormSq T) : ℝ) : ℂ)) := by
    intro b
    change localFilterAct C (diagonal 4 q) (combineIdx L i b) / ((Real.sqrt (tensorNormSq T) : ℝ) : ℂ) = _
    rw [c4_localFilterAct_diagonal 4 q C (combineIdx L i b), Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [c4_prod_combineIdx L (fun s idx => C s idx k) i b, mul_div_assoc]
  simp_rw [hnorm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma c4_reducedDensityMatrix_zero {n : ℕ} {dim : Fin n → ℕ} (L : Finset (Fin n)) :
    reducedDensityMatrix (0 : Tensor n dim) L = 0 := by
  ext i j
  change (∑ b : (s : {s : Fin n // s ∉ L}) → Fin (dim s.1),
      normalizeTensor (0 : Tensor n dim) (combineIdx L i b) *
      star (normalizeTensor (0 : Tensor n dim) (combineIdx L j b))) = 0
  refine Finset.sum_eq_zero fun b _ => ?_
  have h0 : ∀ x, normalizeTensor (0 : Tensor n dim) x = 0 := fun x => by
    change (0 : ℂ) / ((Real.sqrt (tensorNormSq (0 : Tensor n dim)) : ℝ) : ℂ) = 0
    exact zero_div _
  rw [h0, h0, star_zero, mul_zero]

lemma c4_reducedDensityMatrix_eigenvalues_le_one_any {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n))
    (i : (s : L) → Fin (dim s.1)) :
    (reducedDensityMatrix_isHermitian T L).eigenvalues i ≤ 1 := by
  by_cases hT : T = 0
  · subst hT
    have htr : ∑ j : (s : L) → Fin (dim s.1),
        (reducedDensityMatrix_isHermitian (0 : Tensor n dim) L).eigenvalues j = 0 := by
      have h := congr_arg Complex.re
        (c4_trace_aeval_hermitian (reducedDensityMatrix_isHermitian (0 : Tensor n dim) L) Polynomial.X)
      have hlhs : ((Polynomial.aeval (reducedDensityMatrix (0 : Tensor n dim) L)
          (Polynomial.X.map Complex.ofRealHom)).trace).re = 0 := by
        rw [Polynomial.map_X, Polynomial.aeval_X, c4_reducedDensityMatrix_zero L,
          Matrix.trace_zero, Complex.zero_re]
      rw [hlhs, Complex.re_sum] at h
      simpa only [Complex.ofReal_re, Polynomial.eval_X] using h.symm
    have hle : (reducedDensityMatrix_isHermitian (0 : Tensor n dim) L).eigenvalues i ≤ 0 := by
      calc
        (reducedDensityMatrix_isHermitian (0 : Tensor n dim) L).eigenvalues i
          ≤ ∑ j : (s : L) → Fin (dim s.1),
              (reducedDensityMatrix_isHermitian (0 : Tensor n dim) L).eigenvalues j :=
            Finset.single_le_sum
              (fun j _ => c3_reducedDensityMatrix_eigenvalues_nonneg (0 : Tensor n dim) L j)
              (Finset.mem_univ i)
        _ = 0 := htr
    linarith
  · exact c4_reducedDensityMatrix_eigenvalues_le_one T hT L i

lemma c4_reducedDensityMatrix_entropy_tendsto {n : ℕ} {dim : Fin n → ℕ}
    {Tseq : ℕ → Tensor n dim} {T0 : Tensor n dim}
    (hT0 : T0 ≠ 0) (hlim : Filter.Tendsto Tseq Filter.atTop (nhds T0)) (L : Finset (Fin n)) :
    Filter.Tendsto
      (fun k => -∑ i : (s : L) → Fin (dim s.1),
        (reducedDensityMatrix_isHermitian (Tseq k) L).eigenvalues i *
        Real.log ((reducedDensityMatrix_isHermitian (Tseq k) L).eigenvalues i) / Real.log 2)
      Filter.atTop
      (nhds (-∑ i : (s : L) → Fin (dim s.1),
        (reducedDensityMatrix_isHermitian T0 L).eigenvalues i *
        Real.log ((reducedDensityMatrix_isHermitian T0 L).eigenvalues i) / Real.log 2)) :=
  c4_hermitian_entropy_tendsto
    (fun k => reducedDensityMatrix_isHermitian (Tseq k) L)
    (reducedDensityMatrix_isHermitian T0 L)
    (fun k i => c3_reducedDensityMatrix_eigenvalues_nonneg (Tseq k) L i)
    (fun k i => c4_reducedDensityMatrix_eigenvalues_le_one_any (Tseq k) L i)
    (fun i => c3_reducedDensityMatrix_eigenvalues_nonneg T0 L i)
    (fun i => c4_reducedDensityMatrix_eigenvalues_le_one T0 hT0 L i)
    (c4_reducedDensityMatrix_tendsto hT0 hlim L)

lemma c4_shift_tendsto {n : ℕ} {dim : Fin n → ℕ}
    (A : ∀ s : Fin n, Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (K : ℕ) :
    Filter.Tendsto
      (fun k : ℕ => fun s : Fin n =>
        A s + ((1 : ℂ) / ((k + K + 1 : ℕ) : ℂ)) • (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ))
      Filter.atTop (nhds A) := by
  refine tendsto_pi_nhds.mpr fun s => ?_
  have h0 : Filter.Tendsto
      (fun k : ℕ => ((1 : ℂ) / ((k + K + 1 : ℕ) : ℂ)) • (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ))
      Filter.atTop (nhds (0 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ)) := by
    have hsmul := (c2_tendsto_inv_nat_add_one K).smul
      (tendsto_const_nhds (x := (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ)))
    simpa only [zero_smul] using hsmul
  have hadd := (tendsto_const_nhds (x := A s)).add h0
  simpa only [add_zero] using hadd

lemma c4_localFilterAct_shift_tendsto {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim)
    (A : ∀ s : Fin n, Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (K : ℕ) :
    Filter.Tendsto
      (fun k : ℕ => localFilterAct
        (fun s : Fin n =>
          A s + ((1 : ℂ) / ((k + K + 1 : ℕ) : ℂ)) • (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ)) T)
      Filter.atTop (nhds (localFilterAct A T)) :=
  (c4_localFilterAct_continuous T).continuousAt.tendsto.comp (c4_shift_tendsto A K)

lemma c4_cutEntropy_le_log_card {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) :
    cutEntropy T L ≤ Real.log (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2 := by
  by_cases hT : T = 0
  · subst hT
    rw [c3_cutEntropy_zero L]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases h0 : Fintype.card ((s : L) → Fin (dim s.1)) = 0
    · simp only [h0, Nat.cast_zero, Real.log_zero, zero_div, le_refl]
    · have h1 : (1 : ℝ) ≤ (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      exact div_nonneg (Real.log_nonneg h1) (le_of_lt hlog2)
  · let r := Fintype.card ((s : L) → Fin (dim s.1))
    let e := Fintype.equivFin ((s : L) → Fin (dim s.1))
    let u : Fin r → (((s : L) → Fin (dim s.1)) → ℂ) := fun k i => if e i = k then 1 else 0
    apply c3_cutEntropy_le_log_of_range_span T hT L u
    intro v
    refine ⟨fun k => (reducedDensityMatrix T L).mulVec v (e.symm k), ?_⟩
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]

lemma c4_tensorNormSq_diagonal (n q : ℕ) [NeZero n] :
    tensorNormSq (diagonal n q) = (q : ℝ) := by
  change (∑ idx : (∀ _s : Fin n, Fin q),
      ‖if ∀ s t : Fin n, idx s = idx t then (1 : ℂ) else 0‖ ^ 2) = (q : ℝ)
  have hsplit :
      (∑ idx : (∀ _s : Fin n, Fin q),
        ‖if ∀ s t : Fin n, idx s = idx t then (1 : ℂ) else 0‖ ^ 2) =
      ∑ _idx ∈ Finset.univ.filter (fun idx : (∀ _s : Fin n, Fin q) => ∀ s t : Fin n, idx s = idx t),
        (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ => ?_
    split_ifs <;> simp
  rw [hsplit]
  have hbij :
      (∑ _k : Fin q, (1 : ℝ)) =
      ∑ _idx ∈ Finset.univ.filter (fun idx : (∀ _s : Fin n, Fin q) => ∀ s t : Fin n, idx s = idx t),
        (1 : ℝ) := by
    refine Finset.sum_nbij (fun k : Fin q => fun (_s : Fin n) => k) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
    · intro k₁ _ k₂ _ h
      exact congr_fun h 0
    · intro idx hidx
      have hidx' : ∀ s t : Fin n, idx s = idx t := (Finset.mem_filter.mp (Finset.mem_coe.mp hidx)).2
      refine ⟨idx 0, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      funext s
      exact (hidx' s 0).symm
    · intro _ _
      rfl
  rw [← hbij]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma c4_diagonal_ne_zero (n q : ℕ) [NeZero n] (hq : 1 ≤ q) :
    diagonal n q ≠ 0 := by
  intro h
  have h1 : diagonal n q (fun _s : Fin n => (⟨0, by omega⟩ : Fin q)) = 0 := congr_fun h _
  have h2 : diagonal n q (fun _s : Fin n => (⟨0, by omega⟩ : Fin q)) = 1 := by
    simp only [diagonal]
    exact ite_eq_left (fun (_ _ : Fin n) => trivial)
  rw [h2] at h1
  exact one_ne_zero h1

lemma c4_reducedDensityMatrix_diagonal (n q : ℕ) [NeZero n]
    (L : Finset (Fin n)) (hL : L.Nonempty) (hLc : ∃ s : Fin n, s ∉ L) :
    reducedDensityMatrix (diagonal n q) L =
      Matrix.diagonal (fun i : (s : L) → Fin q =>
        if ∀ s t : L, i s = i t then (((q : ℝ)⁻¹ : ℝ) : ℂ) else 0) := by
  obtain ⟨s₀, hs₀⟩ := hL
  obtain ⟨s₁, hs₁⟩ := hLc
  have hnorm : tensorNormSq (diagonal n q) = (q : ℝ) := c4_tensorNormSq_diagonal n q
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hsq : ((Real.sqrt (tensorNormSq (diagonal n q)) : ℝ) : ℂ) *
      star ((Real.sqrt (tensorNormSq (diagonal n q)) : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
    rw [hnorm, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hq0]
  ext i j
  change (∑ b : (s : {s : Fin n // s ∉ L}) → Fin q,
      normalizeTensor (diagonal n q) (combineIdx L i b) *
      star (normalizeTensor (diagonal n q) (combineIdx L j b))) =
    Matrix.diagonal (fun i : (s : L) → Fin q =>
      if ∀ s t : L, i s = i t then (((q : ℝ)⁻¹ : ℝ) : ℂ) else 0) i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    by_cases hconst : ∀ s t : L, i s = i t
    · rw [ite_eq_left hconst]
      let b₀ : (s : {s : Fin n // s ∉ L}) → Fin q := fun _ => i ⟨s₀, hs₀⟩
      rw [Finset.sum_eq_single b₀]
      · let x : ∀ _s : Fin n, Fin q := combineIdx L i b₀
        have hall : ∀ s t : Fin n, x s = x t := by
          intro s t
          have hval : ∀ u : Fin n, x u = i ⟨s₀, hs₀⟩ := fun u => by
            by_cases hu : u ∈ L
            · simp only [x, combineIdx, dite_eq_left hu]
              exact hconst ⟨u, hu⟩ ⟨s₀, hs₀⟩
            · simp only [x, combineIdx, dite_eq_right hu, b₀]
          rw [hval s, hval t]
        change (diagonal n q x / ((Real.sqrt (tensorNormSq (diagonal n q)) : ℝ) : ℂ)) *
            star (diagonal n q x / ((Real.sqrt (tensorNormSq (diagonal n q)) : ℝ) : ℂ)) =
          (((q : ℝ)⁻¹ : ℝ) : ℂ)
        have hd1 : diagonal n q x = 1 := by
          simp only [diagonal]
          exact ite_eq_left hall
        rw [hd1, star_div₀, star_one, div_mul_div_comm, one_mul, hsq, one_div, Complex.ofReal_inv]
      · intro b _ hb
        let x : ∀ _s : Fin n, Fin q := combineIdx L i b
        have hnot : ¬ ∀ s t : Fin n, x s = x t := by
          intro hall
          apply hb
          funext s
          have h1 := hall s.1 s₀
          simp only [x, combineIdx, dite_eq_right s.2, dite_eq_left hs₀] at h1
          exact h1
        change (diagonal n q x / ((Real.sqrt (tensorNormSq (diagonal n q)) : ℝ) : ℂ)) * _ = 0
        have hd0 : diagonal n q x = 0 := by
          simp only [diagonal]
          exact ite_eq_right hnot
        rw [hd0, zero_div, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ b₀) hmem
    · rw [ite_eq_right hconst]
      refine Finset.sum_eq_zero fun b _ => ?_
      let x : ∀ _s : Fin n, Fin q := combineIdx L i b
      have hnot : ¬ ∀ s t : Fin n, x s = x t := by
        intro hall
        apply hconst
        intro s t
        have h1 := hall s.1 t.1
        simp only [x, combineIdx, dite_eq_left s.2, dite_eq_left t.2] at h1
        exact h1
      change (diagonal n q x / ((Real.sqrt (tensorNormSq (diagonal n q)) : ℝ) : ℂ)) * _ = 0
      have hd0 : diagonal n q x = 0 := by
        simp only [diagonal]
        exact ite_eq_right hnot
      rw [hd0, zero_div, zero_mul]
  · rw [Matrix.diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun b _ => ?_
    let xi : ∀ _s : Fin n, Fin q := combineIdx L i b
    let xj : ∀ _s : Fin n, Fin q := combineIdx L j b
    by_cases hi : ∀ s t : Fin n, xi s = xi t
    · have hj : ¬ ∀ s t : Fin n, xj s = xj t := by
        intro hallj
        apply hij
        funext s
        have h1 := hi s.1 s₁
        have h2 := hallj s.1 s₁
        simp only [xi, xj, combineIdx, dite_eq_left s.2, dite_eq_right hs₁] at h1 h2
        exact h1.trans h2.symm
      change _ * star (diagonal n q xj / ((Real.sqrt (tensorNormSq (diagonal n q)) : ℝ) : ℂ)) = 0
      have hd0 : diagonal n q xj = 0 := by
        simp only [diagonal]
        exact ite_eq_right hj
      rw [hd0, zero_div, star_zero, mul_zero]
    · change (diagonal n q xi / ((Real.sqrt (tensorNormSq (diagonal n q)) : ℝ) : ℂ)) * _ = 0
      have hd0 : diagonal n q xi = 0 := by
        simp only [diagonal]
        exact ite_eq_right hi
      rw [hd0, zero_div, zero_mul]

lemma c4_diagonal_rdm_entropy (n q : ℕ) [NeZero n] (hq : 1 ≤ q)
    (L : Finset (Fin n)) (hL : L.Nonempty) (hLc : ∃ s : Fin n, s ∉ L) :
    (-∑ i : (s : L) → Fin q,
      (reducedDensityMatrix_isHermitian (diagonal n q) L).eigenvalues i *
      Real.log ((reducedDensityMatrix_isHermitian (diagonal n q) L).eigenvalues i) / Real.log 2) =
      Real.log (q : ℝ) / Real.log 2 := by
  let w : ((s : L) → Fin q) → ℝ := fun i => if ∀ s t : L, i s = i t then (q : ℝ)⁻¹ else 0
  have hdiag : reducedDensityMatrix (diagonal n q) L = Matrix.diagonal (fun i => (w i : ℂ)) := by
    rw [c4_reducedDensityMatrix_diagonal n q L hL hLc]
    congr 1
    funext i
    dsimp only [w]
    split_ifs <;> simp
  rw [c3_cutEntropy_diagonal_matrix (reducedDensityMatrix_isHermitian (diagonal n q) L) w hdiag]
  let S : Finset ((s : L) → Fin q) :=
    Finset.univ.filter (fun i : (s : L) → Fin q => ∀ s t : L, i s = i t)
  obtain ⟨s₀, hs₀⟩ := hL
  have hcard : S.card = q := by
    have hbij : (∑ _k : Fin q, (1 : ℕ)) = ∑ _i ∈ S, (1 : ℕ) := by
      refine Finset.sum_nbij (fun k : Fin q => fun (_s : L) => k) ?_ ?_ ?_ ?_
      · intro k _
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
      · intro k₁ _ k₂ _ h
        exact congr_fun h ⟨s₀, hs₀⟩
      · intro i hi
        have hi' : ∀ s t : L, i s = i t := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        refine ⟨i ⟨s₀, hs₀⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        funext s
        exact (hi' s ⟨s₀, hs₀⟩).symm
      · intro _ _
        rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hbij
    exact hbij.symm
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hent := c2_entropy_eq_log_card_of_uniform w S hS
    (fun i hi => by
      have hi' : ∀ s t : L, i s = i t := (Finset.mem_filter.mp hi).2
      simp only [w, ite_eq_left hi', hcard, one_div])
    (fun i hi => by
      have hi' : ¬ ∀ s t : L, i s = i t := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [w, ite_eq_right hi'])
  rw [hcard] at hent
  exact hent

lemma c4_cutEntropy_eq_rdm_entropy {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) :
    cutEntropy T L =
      -∑ i : (s : L) → Fin (dim s.1),
        (reducedDensityMatrix_isHermitian T L).eigenvalues i *
        Real.log ((reducedDensityMatrix_isHermitian T L).eigenvalues i) / Real.log 2 := rfl

lemma c4_sqrt_two_bounds : (1 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  constructor
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]
    exact Real.sqrt_le_sqrt (by norm_num)

lemma c4_cutEntropy_localFilterAct_diagonal_le_any (q : ℕ) (hq : 1 ≤ q)
    (C : ∀ _s : Fin 4, Matrix (Fin q) (Fin q) ℂ) (L : Finset (Fin 4)) :
    cutEntropy (localFilterAct C (diagonal 4 q)) L ≤ Real.log (q : ℝ) / Real.log 2 := by
  by_cases hT : localFilterAct C (diagonal 4 q) = 0
  · rw [hT, c3_cutEntropy_zero L]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_nonneg (Real.log_nonneg hq1) (le_of_lt (Real.log_pos (by norm_num)))
  · exact c4_cutEntropy_localFilterAct_diagonal_le q C hT L

lemma c4_squareCroftonEntropy_le_of_cut_le {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (B : ℝ)
    (hB : ∀ L : Finset (Fin 4), cutEntropy T L ≤ B) :
    squareCroftonEntropy T ≤ 2 * B := by
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by linarith [c4_sqrt_two_bounds]
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by linarith [c4_sqrt_two_bounds]
  unfold squareCroftonEntropy
  nlinarith [hw1, hw2,
    hB {0}, hB {1}, hB {2}, hB {3},
    hB {0, 1}, hB {1, 2}, hB {2, 3}, hB {0, 3}]

lemma c4_squareCroftonEntropy_diagonal (q : ℕ) (hq : 1 ≤ q) :
    squareCroftonEntropy (diagonal 4 q) = 2 * Real.log (q : ℝ) / Real.log 2 := by
  have hcut : ∀ L : Finset (Fin 4), L.Nonempty → (∃ s : Fin 4, s ∉ L) →
      cutEntropy (diagonal 4 q) L = Real.log (q : ℝ) / Real.log 2 := fun L hL hLc => by
    rw [c4_cutEntropy_eq_rdm_entropy]
    exact c4_diagonal_rdm_entropy 4 q hq L hL hLc
  unfold squareCroftonEntropy
  repeat rw [hcut _ (by decide) (by decide)]
  ring

theorem c4_squareCroftonPrice_diagonal (q : ℕ) (hq : 1 ≤ q) :
    squareCroftonSup (diagonal 4 q) = 2 * Real.log (q : ℝ) / Real.log 2 := by
  apply c2_squareCroftonPrice_diagonal_of_bounds q (c4_squareCroftonEntropy_diagonal q hq)
  intro C _
  have h := c4_squareCroftonEntropy_le_of_cut_le (localFilterAct C (diagonal 4 q))
    (Real.log (q : ℝ) / Real.log 2) (c4_cutEntropy_localFilterAct_diagonal_le_any q hq C)
  rw [← mul_div_assoc] at h
  exact h

lemma c4_squareCroftonEntropy_bddAbove {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    BddAbove { v : ℝ | ∃ C : (∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ),
      localInvertible C ∧ v = squareCroftonEntropy (localFilterAct C T) } := by
  let f : Finset (Fin 4) → ℝ := fun L =>
    max (0 : ℝ) (Real.log (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2)
  let B : ℝ := ∑ L : Finset (Fin 4), f L
  refine ⟨2 * B, ?_⟩
  rintro v ⟨C, _, rfl⟩
  apply c4_squareCroftonEntropy_le_of_cut_le
  intro L
  calc
    cutEntropy (localFilterAct C T) L
      ≤ Real.log (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2 :=
        c4_cutEntropy_le_log_card (localFilterAct C T) L
    _ ≤ f L := le_max_right (0 : ℝ) _
    _ ≤ B := Finset.single_le_sum (f := f) (fun _ _ => le_max_left (0 : ℝ) _) (Finset.mem_univ L)

lemma c4_localFilterAct_one {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) :
    localFilterAct (fun _s => (1 : Matrix (Fin (dim _s)) (Fin (dim _s)) ℂ)) T = T := by
  funext idx
  simp only [localFilterAct, Matrix.one_apply]
  rw [Finset.sum_eq_single idx]
  · have hprod : (∏ s : Fin n, if idx s = idx s then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun _ _ => ite_eq_left rfl
    rw [hprod, one_mul]
  · intro j _ hj
    have hex : ∃ s : Fin n, idx s ≠ j s := by
      by_contra hall
      apply hj
      funext s
      by_contra hne
      exact hall ⟨s, Ne.symm hne⟩
    obtain ⟨s, hs⟩ := hex
    have hprod : (∏ t : Fin n, if idx t = j t then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)
    rw [hprod, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ idx) h

lemma c4_localFilterAct_zero {n : ℕ} {dim : Fin n → ℕ}
    (A : ∀ s : Fin n, Matrix (Fin (dim s)) (Fin (dim s)) ℂ) :
    localFilterAct A (0 : Tensor n dim) = 0 := by
  funext idx
  simp only [localFilterAct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

lemma c4_localFilterAct_ne_zero_of_inv {n : ℕ} {dim : Fin n → ℕ}
    {B : ∀ s : Fin n, Matrix (Fin (dim s)) (Fin (dim s)) ℂ}
    {T : Tensor n dim} (hB : localInvertible B) (hT : T ≠ 0) :
    localFilterAct B T ≠ 0 := by
  intro hzero
  have hinv : ∀ s : Fin n, ∃ M : Matrix (Fin (dim s)) (Fin (dim s)) ℂ, M * B s = 1 := fun s => by
    obtain ⟨u, hu⟩ := hB s
    refine ⟨u.inv, ?_⟩
    rw [← hu]
    exact u.inv_val
  choose Binv hBinv using hinv
  apply hT
  calc
    T = localFilterAct (fun _s => (1 : Matrix (Fin (dim _s)) (Fin (dim _s)) ℂ)) T :=
        (c4_localFilterAct_one T).symm
    _ = localFilterAct (fun s => Binv s * B s) T := by
        congr 1
        funext s
        exact (hBinv s).symm
    _ = localFilterAct Binv (localFilterAct B T) := c4_localFilterAct_mul Binv B T
    _ = localFilterAct Binv (0 : Tensor n dim) := by rw [hzero]
    _ = 0 := c4_localFilterAct_zero Binv

lemma c4_squareCroftonEntropy_tendsto {dim : Fin 4 → ℕ}
    {Tseq : ℕ → Tensor 4 dim} {T0 : Tensor 4 dim}
    (hT0 : T0 ≠ 0) (hlim : Filter.Tendsto Tseq Filter.atTop (nhds T0)) :
    Filter.Tendsto (fun k => squareCroftonEntropy (Tseq k)) Filter.atTop
      (nhds (squareCroftonEntropy T0)) := by
  have hcut : ∀ L : Finset (Fin 4),
      Filter.Tendsto (fun k => cutEntropy (Tseq k) L) Filter.atTop (nhds (cutEntropy T0 L)) := fun L => by
    simp_rw [c4_cutEntropy_eq_rdm_entropy]
    exact c4_reducedDensityMatrix_entropy_tendsto hT0 hlim L
  unfold squareCroftonEntropy
  repeat (first
    | apply Filter.Tendsto.add
    | apply Filter.Tendsto.const_mul
    | exact hcut _)

theorem c4_squareCroftonPrice_mono {dim : Fin 4 → ℕ} (T : Tensor 4 dim)
    (A : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hAT : localFilterAct A T ≠ 0) :
    squareCroftonSup (localFilterAct A T) ≤ squareCroftonSup T := by
  apply c2_squareCroftonPrice_mono_of_inv_approx T A (c4_squareCroftonEntropy_bddAbove T)
  intro B hB
  let BA : ∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ := fun s => B s * A s
  have hBAT : localFilterAct BA T ≠ 0 := by
    rw [show localFilterAct BA T = localFilterAct B (localFilterAct A T) from
      c4_localFilterAct_mul B A T]
    exact c4_localFilterAct_ne_zero_of_inv hB hAT
  obtain ⟨K, hK⟩ := c3_exists_localInvertible_shift BA
  refine ⟨fun k s => BA s + ((1 : ℂ) / ((k + K + 1 : ℕ) : ℂ)) • 1, hK, ?_⟩
  exact c4_squareCroftonEntropy_tendsto hBAT (c4_localFilterAct_shift_tendsto T BA K)

def c5_piProdEquiv {α : Type*} (d₁ d₂ : α → ℕ) :
    (∀ s : α, Fin (d₁ s * d₂ s)) ≃ (∀ s : α, Fin (d₁ s)) × (∀ s : α, Fin (d₂ s)) where
  toFun f := (fun s => (finProdFinEquiv.symm (f s)).1, fun s => (finProdFinEquiv.symm (f s)).2)
  invFun p := fun s => finProdFinEquiv (p.1 s, p.2 s)
  left_inv f := funext fun s => by simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv p := Prod.ext
    (funext fun s => by simp only [Equiv.symm_apply_apply])
    (funext fun s => by simp only [Equiv.symm_apply_apply])

lemma c5_piProdEquiv_symm_fst {α : Type*} (d₁ d₂ : α → ℕ)
    (b₁ : ∀ s : α, Fin (d₁ s)) (b₂ : ∀ s : α, Fin (d₂ s)) :
    (fun s => (finProdFinEquiv.symm ((c5_piProdEquiv d₁ d₂).symm (b₁, b₂) s)).1) = b₁ := by
  funext s
  simp only [c5_piProdEquiv, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]

lemma c5_piProdEquiv_symm_snd {α : Type*} (d₁ d₂ : α → ℕ)
    (b₁ : ∀ s : α, Fin (d₁ s)) (b₂ : ∀ s : α, Fin (d₂ s)) :
    (fun s => (finProdFinEquiv.symm ((c5_piProdEquiv d₁ d₂).symm (b₁, b₂) s)).2) = b₂ := by
  funext s
  simp only [c5_piProdEquiv, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]

lemma c5_tensorNormSq_nonneg {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) :
    0 ≤ tensorNormSq T := by
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma c5_tensorNormSq_tensorProd {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (T : Tensor n d₁) (U : Tensor n d₂) :
    tensorNormSq (tensorProd T U) = tensorNormSq T * tensorNormSq U := by
  simp only [tensorNormSq, tensorProd]
  rw [← Equiv.sum_comp (c5_piProdEquiv d₁ d₂).symm]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  rw [c5_piProdEquiv_symm_fst, c5_piProdEquiv_symm_snd, norm_mul, mul_pow]

lemma c5_normalizeTensor_tensorProd {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (T : Tensor n d₁) (U : Tensor n d₂) (idx : ∀ s : Fin n, Fin (d₁ s * d₂ s)) :
    normalizeTensor (tensorProd T U) idx =
      normalizeTensor T (fun s => (finProdFinEquiv.symm (idx s)).1) *
      normalizeTensor U (fun s => (finProdFinEquiv.symm (idx s)).2) := by
  simp only [normalizeTensor, tensorProd, c5_tensorNormSq_tensorProd]
  rw [Real.sqrt_mul (c5_tensorNormSq_nonneg T), Complex.ofReal_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma c5_combineIdx_fst {n : ℕ} {d₁ d₂ : Fin n → ℕ} (L : Finset (Fin n))
    (a : ∀ s : {s : Fin n // s ∈ L}, Fin (d₁ s.1 * d₂ s.1))
    (b : ∀ s : {s : Fin n // s ∉ L}, Fin (d₁ s.1 * d₂ s.1)) :
    (fun s : Fin n => (finProdFinEquiv.symm (@combineIdx n (fun t => d₁ t * d₂ t) L a b s)).1) =
      combineIdx L (fun s => (finProdFinEquiv.symm (a s)).1)
        (fun s => (finProdFinEquiv.symm (b s)).1) := by
  funext s
  by_cases hs : s ∈ L
  · simp only [combineIdx, hs, ↓reduceDIte]
  · simp only [combineIdx, hs, ↓reduceDIte]

lemma c5_combineIdx_snd {n : ℕ} {d₁ d₂ : Fin n → ℕ} (L : Finset (Fin n))
    (a : ∀ s : {s : Fin n // s ∈ L}, Fin (d₁ s.1 * d₂ s.1))
    (b : ∀ s : {s : Fin n // s ∉ L}, Fin (d₁ s.1 * d₂ s.1)) :
    (fun s : Fin n => (finProdFinEquiv.symm (@combineIdx n (fun t => d₁ t * d₂ t) L a b s)).2) =
      combineIdx L (fun s => (finProdFinEquiv.symm (a s)).2)
        (fun s => (finProdFinEquiv.symm (b s)).2) := by
  funext s
  by_cases hs : s ∈ L
  · simp only [combineIdx, hs, ↓reduceDIte]
  · simp only [combineIdx, hs, ↓reduceDIte]

noncomputable def c5_cutEquiv {n : ℕ} (d₁ d₂ : Fin n → ℕ) (L : Finset (Fin n)) :
    (∀ s : {s : Fin n // s ∈ L}, Fin (d₁ s.1 * d₂ s.1)) ≃
      Fin (Fintype.card (∀ s : {s : Fin n // s ∈ L}, Fin (d₁ s.1)) *
           Fintype.card (∀ s : {s : Fin n // s ∈ L}, Fin (d₂ s.1))) :=
  (c5_piProdEquiv (fun s : {s : Fin n // s ∈ L} => d₁ s.1)
                  (fun s : {s : Fin n // s ∈ L} => d₂ s.1)).trans
    ((Equiv.prodCongr
        (Fintype.equivFin (∀ s : {s : Fin n // s ∈ L}, Fin (d₁ s.1)))
        (Fintype.equivFin (∀ s : {s : Fin n // s ∈ L}, Fin (d₂ s.1)))).trans
      finProdFinEquiv)

lemma c5_cutEquiv_symm_fst {n : ℕ} (d₁ d₂ : Fin n → ℕ) (L : Finset (Fin n))
    (k : Fin (Fintype.card (∀ s : {s : Fin n // s ∈ L}, Fin (d₁ s.1)) *
              Fintype.card (∀ s : {s : Fin n // s ∈ L}, Fin (d₂ s.1)))) :
    (fun s => (finProdFinEquiv.symm ((c5_cutEquiv d₁ d₂ L).symm k s)).1) =
      (Fintype.equivFin (∀ s : {s : Fin n // s ∈ L}, Fin (d₁ s.1))).symm
        (finProdFinEquiv.symm k).1 := by
  funext s
  simp only [c5_cutEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    c5_piProdEquiv, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
  rfl

lemma c5_cutEquiv_symm_snd {n : ℕ} (d₁ d₂ : Fin n → ℕ) (L : Finset (Fin n))
    (k : Fin (Fintype.card (∀ s : {s : Fin n // s ∈ L}, Fin (d₁ s.1)) *
              Fintype.card (∀ s : {s : Fin n // s ∈ L}, Fin (d₂ s.1)))) :
    (fun s => (finProdFinEquiv.symm ((c5_cutEquiv d₁ d₂ L).symm k s)).2) =
      (Fintype.equivFin (∀ s : {s : Fin n // s ∈ L}, Fin (d₂ s.1))).symm
        (finProdFinEquiv.symm k).2 := by
  funext s
  simp only [c5_cutEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    c5_piProdEquiv, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
  rfl

lemma c5_reducedDensityMatrix_tensorProd {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (T : Tensor n d₁) (U : Tensor n d₂) (L : Finset (Fin n)) :
    Matrix.reindex (c5_cutEquiv d₁ d₂ L) (c5_cutEquiv d₁ d₂ L)
      (reducedDensityMatrix (tensorProd T U) L) =
    c2_kron
      (Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _) (reducedDensityMatrix T L))
      (Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _) (reducedDensityMatrix U L)) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, c2_kron, Matrix.of_apply,
    reducedDensityMatrix]
  rw [← Equiv.sum_comp (c5_piProdEquiv (fun s : {s : Fin n // s ∉ L} => d₁ s.1)
      (fun s : {s : Fin n // s ∉ L} => d₂ s.1)).symm]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  rw [c5_normalizeTensor_tensorProd, c5_normalizeTensor_tensorProd, star_mul']
  simp only [c5_combineIdx_fst, c5_combineIdx_snd, c5_cutEquiv_symm_fst, c5_cutEquiv_symm_snd,
    c5_piProdEquiv_symm_fst, c5_piProdEquiv_symm_snd]
  ring

lemma c5_cutEntropy_tensorProd {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    {T : Tensor n d₁} {U : Tensor n d₂} (hT : T ≠ 0) (hU : U ≠ 0) (L : Finset (Fin n)) :
    cutEntropy (tensorProd T U) L = cutEntropy T L + cutEntropy U L := by
  rw [c4_cutEntropy_eq_rdm_entropy, c4_cutEntropy_eq_rdm_entropy, c4_cutEntropy_eq_rdm_entropy]
  exact c4_reindex_kron_entropy
    (Fintype.equivFin _) (Fintype.equivFin _) (c5_cutEquiv d₁ d₂ L)
    (reducedDensityMatrix_isHermitian T L)
    (reducedDensityMatrix_isHermitian U L)
    (reducedDensityMatrix_isHermitian (tensorProd T U) L)
    (c3_reducedDensityMatrix_eigenvalues_sum T hT L)
    (c3_reducedDensityMatrix_eigenvalues_sum U hU L)
    (c5_reducedDensityMatrix_tensorProd T U L)

lemma c5_squareCroftonEntropy_tensorProd {d₁ d₂ : Fin 4 → ℕ}
    {T : Tensor 4 d₁} {U : Tensor 4 d₂} (hT : T ≠ 0) (hU : U ≠ 0) :
    squareCroftonEntropy (tensorProd T U) =
      squareCroftonEntropy T + squareCroftonEntropy U := by
  simp only [squareCroftonEntropy, c5_cutEntropy_tensorProd hT hU]
  ring

def c5_kronFilter {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (C₁ : ∀ s : Fin n, Matrix (Fin (d₁ s)) (Fin (d₁ s)) ℂ)
    (C₂ : ∀ s : Fin n, Matrix (Fin (d₂ s)) (Fin (d₂ s)) ℂ) :
    ∀ s : Fin n, Matrix (Fin (d₁ s * d₂ s)) (Fin (d₁ s * d₂ s)) ℂ :=
  fun s => c2_kron (C₁ s) (C₂ s)

lemma c5_kron_one (m n : ℕ) :
    c2_kron (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  simp only [c2_kron, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, mul_one]
  · simp only [hij, ↓reduceIte]
    have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun h =>
      hij (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h2 =>
        hne (Prod.ext h1 h2)
      simp only [h1, h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

lemma c5_kronFilter_invertible {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    {C₁ : ∀ s : Fin n, Matrix (Fin (d₁ s)) (Fin (d₁ s)) ℂ}
    {C₂ : ∀ s : Fin n, Matrix (Fin (d₂ s)) (Fin (d₂ s)) ℂ}
    (h₁ : localInvertible C₁) (h₂ : localInvertible C₂) :
    localInvertible (c5_kronFilter C₁ C₂) := by
  intro s
  rcases h₁ s with ⟨u₁, hu₁⟩
  rcases h₂ s with ⟨u₂, hu₂⟩
  refine ⟨⟨c2_kron u₁.val u₂.val, c2_kron u₁.inv u₂.inv, ?_, ?_⟩, ?_⟩
  · rw [c2_kron_mul, u₁.val_inv, u₂.val_inv, c5_kron_one]
  · rw [c2_kron_mul, u₁.inv_val, u₂.inv_val, c5_kron_one]
  · simp only [c5_kronFilter, hu₁, hu₂]

lemma c5_localFilterAct_kronFilter {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (C₁ : ∀ s : Fin n, Matrix (Fin (d₁ s)) (Fin (d₁ s)) ℂ)
    (C₂ : ∀ s : Fin n, Matrix (Fin (d₂ s)) (Fin (d₂ s)) ℂ)
    (T : Tensor n d₁) (U : Tensor n d₂) :
    localFilterAct (c5_kronFilter C₁ C₂) (tensorProd T U) =
      tensorProd (localFilterAct C₁ T) (localFilterAct C₂ U) := by
  funext idx
  simp only [localFilterAct, tensorProd, c5_kronFilter, c2_kron, Matrix.of_apply]
  rw [← Equiv.sum_comp (c5_piProdEquiv d₁ d₂).symm]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  have hf1 : (fun s => (finProdFinEquiv.symm ((c5_piProdEquiv d₁ d₂).symm (j₁, j₂) s)).1) = j₁ :=
    c5_piProdEquiv_symm_fst d₁ d₂ j₁ j₂
  have hf2 : (fun s => (finProdFinEquiv.symm ((c5_piProdEquiv d₁ d₂).symm (j₁, j₂) s)).2) = j₂ :=
    c5_piProdEquiv_symm_snd d₁ d₂ j₁ j₂
  have hp1 : ∀ s, (finProdFinEquiv.symm ((c5_piProdEquiv d₁ d₂).symm (j₁, j₂) s)).1 = j₁ s :=
    fun s => congr_fun hf1 s
  have hp2 : ∀ s, (finProdFinEquiv.symm ((c5_piProdEquiv d₁ d₂).symm (j₁, j₂) s)).2 = j₂ s :=
    fun s => congr_fun hf2 s
  rw [hf1, hf2]
  simp only [hp1, hp2, Finset.prod_mul_distrib]
  ring

theorem c5_squareCroftonPrice_tensorProd_superadd {d₁ d₂ : Fin 4 → ℕ}
    {T : Tensor 4 d₁} {U : Tensor 4 d₂} (hT : T ≠ 0) (hU : U ≠ 0) :
    squareCroftonSup T + squareCroftonSup U ≤ squareCroftonSup (tensorProd T U) := by
  have hneT : { v : ℝ | ∃ A : (∀ s : Fin 4, Matrix (Fin (d₁ s)) (Fin (d₁ s)) ℂ),
      localInvertible A ∧ v = squareCroftonEntropy (localFilterAct A T) }.Nonempty :=
    ⟨squareCroftonEntropy T, fun _ => 1, fun _ => isUnit_one, by rw [c4_localFilterAct_one]⟩
  have hneU : { v : ℝ | ∃ B : (∀ s : Fin 4, Matrix (Fin (d₂ s)) (Fin (d₂ s)) ℂ),
      localInvertible B ∧ v = squareCroftonEntropy (localFilterAct B U) }.Nonempty :=
    ⟨squareCroftonEntropy U, fun _ => 1, fun _ => isUnit_one, by rw [c4_localFilterAct_one]⟩
  have hpair : ∀ (A : ∀ s : Fin 4, Matrix (Fin (d₁ s)) (Fin (d₁ s)) ℂ)
      (B : ∀ s : Fin 4, Matrix (Fin (d₂ s)) (Fin (d₂ s)) ℂ),
      localInvertible A → localInvertible B →
      squareCroftonEntropy (localFilterAct A T) + squareCroftonEntropy (localFilterAct B U) ≤
        squareCroftonSup (tensorProd T U) := by
    intro A B hA hB
    have hAT : localFilterAct A T ≠ 0 := c4_localFilterAct_ne_zero_of_inv hA hT
    have hBU : localFilterAct B U ≠ 0 := c4_localFilterAct_ne_zero_of_inv hB hU
    rw [← c5_squareCroftonEntropy_tensorProd hAT hBU, ← c5_localFilterAct_kronFilter A B T U]
    exact le_csSup (c4_squareCroftonEntropy_bddAbove (tensorProd T U))
      ⟨c5_kronFilter A B, c5_kronFilter_invertible hA hB, rfl⟩
  have hstep1 : ∀ (A : ∀ s : Fin 4, Matrix (Fin (d₁ s)) (Fin (d₁ s)) ℂ),
      localInvertible A →
      squareCroftonEntropy (localFilterAct A T) + squareCroftonSup U ≤
        squareCroftonSup (tensorProd T U) := by
    intro A hA
    have hle : squareCroftonSup U ≤
        squareCroftonSup (tensorProd T U) - squareCroftonEntropy (localFilterAct A T) := by
      refine csSup_le hneU ?_
      rintro v ⟨B, hB, rfl⟩
      linarith [hpair A B hA hB]
    linarith
  have hstep2 : squareCroftonSup T ≤
      squareCroftonSup (tensorProd T U) - squareCroftonSup U := by
    refine csSup_le hneT ?_
    rintro v ⟨A, hA, rfl⟩
    linarith [hstep1 A hA]
  linarith

theorem c5_target_3_established_core :
    (∀ (q : ℕ), 1 ≤ q → squareCroftonSup (diagonal 4 q) = 2 * Real.log (q : ℝ) / Real.log 2) ∧
    (∀ (dim : Fin 4 → ℕ) (T : Tensor 4 dim)
      (A : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ),
      localFilterAct A T ≠ 0 → squareCroftonSup (localFilterAct A T) ≤ squareCroftonSup T) ∧
    (∀ (d₁ d₂ : Fin 4 → ℕ) (T : Tensor 4 d₁) (U : Tensor 4 d₂),
      T ≠ 0 → U ≠ 0 →
      squareCroftonSup T + squareCroftonSup U ≤ squareCroftonSup (tensorProd T U)) := by
  refine ⟨c4_squareCroftonPrice_diagonal, ?_, ?_⟩
  · intro _dim T A hAT
    exact c4_squareCroftonPrice_mono T A hAT
  · intro _d₁ _d₂ _T _U _hT _hU
    apply c5_squareCroftonPrice_tensorProd_superadd <;> assumption

theorem c5_squareCroftonPrice_diagonal_one :
    squareCroftonSup (diagonal 4 1) = 0 := by
  rw [c4_squareCroftonPrice_diagonal 1 le_rfl]
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div]

theorem c5_squareCroftonPrice_eq_of_mutual_filter {dim : Fin 4 → ℕ}
    (T U : Tensor 4 dim)
    (A B : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hT : T ≠ 0) (hU : U ≠ 0)
    (hAT : localFilterAct A T = U) (hBU : localFilterAct B U = T) :
    squareCroftonSup T = squareCroftonSup U := by
  have h1 : squareCroftonSup U ≤ squareCroftonSup T := by
    rw [← hAT]
    exact c4_squareCroftonPrice_mono T A (by rw [hAT]; exact hU)
  have h2 : squareCroftonSup T ≤ squareCroftonSup U := by
    rw [← hBU]
    exact c4_squareCroftonPrice_mono U B (by rw [hBU]; exact hT)
  exact le_antisymm h2 h1

theorem c5_squareCroftonPrice_diagonal_pow (q k : ℕ) (hq : 1 ≤ q) :
    squareCroftonSup (diagonal 4 (q ^ k)) =
      (k : ℝ) * squareCroftonSup (diagonal 4 q) := by
  have hqk : 1 ≤ q ^ k := by
    induction k with
    | zero => simp only [pow_zero, le_refl]
    | succ _n ih =>
      rw [pow_succ]
      nlinarith
  rw [c4_squareCroftonPrice_diagonal (q ^ k) hqk,
    c4_squareCroftonPrice_diagonal q hq,
    Nat.cast_pow, Real.log_pow]
  ring

lemma qte_powDim_eq_pow (dim : Fin 4 → ℕ) (k : ℕ) (s : Fin 4) :
    powDim4 dim k s = (dim s) ^ k := by
  induction k with
  | zero => simp only [powDim4, pow_zero]
  | succ k ih => simp only [powDim4, ih, pow_succ]

lemma qte_powDim_add (dim : Fin 4 → ℕ) (m n : ℕ) :
    powDim4 dim (m + n) = fun s => powDim4 dim m s * powDim4 dim n s := by
  funext s
  simp only [qte_powDim_eq_pow, pow_add]

lemma qte_powDim_mul (dim : Fin 4 → ℕ) (m n : ℕ) :
    powDim4 dim (m * n) = powDim4 (powDim4 dim m) n := by
  funext s
  simp only [qte_powDim_eq_pow, pow_mul]

lemma qte_powDim_const (q k : ℕ) :
    powDim4 (fun _ => q) k = fun _ => q ^ k := by
  funext s
  exact qte_powDim_eq_pow (fun _ => q) k s

lemma qte_powDim_prod (d₁ d₂ : Fin 4 → ℕ) (k : ℕ) :
    powDim4 (fun s => d₁ s * d₂ s) k = fun s => powDim4 d₁ k s * powDim4 d₂ k s := by
  funext s
  simp only [qte_powDim_eq_pow, mul_pow]

lemma qte_squareCroftonPrice_pow_zero {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    squareCroftonSup (tensorPow4 T 0) = 0 :=
  c5_squareCroftonPrice_diagonal_one

lemma qte_tensorProd_ne_zero {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    {T : Tensor n d₁} {U : Tensor n d₂} (hT : T ≠ 0) (hU : U ≠ 0) :
    tensorProd T U ≠ 0 := by
  have hT' : ∃ i, T i ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (funext h)
  have hU' : ∃ j, U j ≠ 0 := by
    by_contra h
    push Not at h
    exact hU (funext h)
  rcases hT' with ⟨i, hi⟩
  rcases hU' with ⟨j, hj⟩
  intro h0
  have hval := congrFun h0 (fun s => finProdFinEquiv (i s, j s))
  simp only [tensorProd, Equiv.symm_apply_apply, Pi.zero_apply] at hval
  exact mul_ne_zero hi hj hval

lemma qte_tensorPow_ne_zero {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) (k : ℕ) :
    tensorPow4 T k ≠ 0 := by
  induction k with
  | zero => exact c4_diagonal_ne_zero 4 1 le_rfl
  | succ k ih => exact qte_tensorProd_ne_zero ih hT

def qte_reindexTensor {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (e : ∀ s : Fin n, Fin (d₁ s) ≃ Fin (d₂ s)) (T : Tensor n d₁) : Tensor n d₂ :=
  fun idx => T (fun s => (e s).symm (idx s))

lemma qte_reindexTensor_refl {n : ℕ} {d : Fin n → ℕ} (T : Tensor n d) :
    qte_reindexTensor (fun _ => Equiv.refl _) T = T := rfl

lemma qte_reindexTensor_comp {n : ℕ} {d₁ d₂ d₃ : Fin n → ℕ}
    (e₁ : ∀ s : Fin n, Fin (d₁ s) ≃ Fin (d₂ s))
    (e₂ : ∀ s : Fin n, Fin (d₂ s) ≃ Fin (d₃ s))
    (T : Tensor n d₁) :
    qte_reindexTensor e₂ (qte_reindexTensor e₁ T) =
      qte_reindexTensor (fun s => (e₁ s).trans (e₂ s)) T := rfl

lemma qte_reindexTensor_symm {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (e : ∀ s : Fin n, Fin (d₁ s) ≃ Fin (d₂ s)) (T : Tensor n d₁) :
    qte_reindexTensor (fun s => (e s).symm) (qte_reindexTensor e T) = T := by
  funext idx
  simp only [qte_reindexTensor, Equiv.symm_symm, Equiv.symm_apply_apply]

lemma qte_reindexTensor_ne_zero {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (e : ∀ s : Fin n, Fin (d₁ s) ≃ Fin (d₂ s)) {T : Tensor n d₁} (hT : T ≠ 0) :
    qte_reindexTensor e T ≠ 0 := by
  intro h0
  apply hT
  rw [← qte_reindexTensor_symm e T, h0]
  funext idx
  rfl

lemma qte_reindexTensor_tensorProd {n : ℕ} {d₁ d₂ d₁' d₂' : Fin n → ℕ}
    (e₁ : ∀ s : Fin n, Fin (d₁ s) ≃ Fin (d₁' s))
    (e₂ : ∀ s : Fin n, Fin (d₂ s) ≃ Fin (d₂' s))
    (T : Tensor n d₁) (U : Tensor n d₂) :
    tensorProd (qte_reindexTensor e₁ T) (qte_reindexTensor e₂ U) =
      qte_reindexTensor
        (fun s => finProdFinEquiv.symm.trans ((Equiv.prodCongr (e₁ s) (e₂ s)).trans finProdFinEquiv))
        (tensorProd T U) := by
  funext idx
  simp only [tensorProd, qte_reindexTensor, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_apply_apply]
  rfl

def qte_permMatrix {m : ℕ} (e : Fin m ≃ Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if j = e.symm i then 1 else 0

lemma qte_localFilterAct_perm {n : ℕ} {dim : Fin n → ℕ}
    (e : ∀ s : Fin n, Fin (dim s) ≃ Fin (dim s)) (T : Tensor n dim) :
    localFilterAct (fun s => qte_permMatrix (e s)) T = qte_reindexTensor e T := by
  funext idx
  simp only [localFilterAct, qte_permMatrix, qte_reindexTensor, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun s => (e s).symm (idx s))]
  · simp only [↓reduceIte, Finset.prod_const_one, one_mul]
  · intro j _ hj
    have hne : ∃ s, j s ≠ (e s).symm (idx s) := by
      by_contra h
      push Not at h
      exact hj (funext h)
    rcases hne with ⟨s, hs⟩
    have hprod : (∏ t : Fin n, if j t = (e t).symm (idx t) then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, ↓reduceIte])
    rw [hprod, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

lemma qte_squareCroftonPrice_reindex_of_eq {d₁ d₂ : Fin 4 → ℕ}
    (h : d₁ = d₂) (e : ∀ s : Fin 4, Fin (d₁ s) ≃ Fin (d₂ s))
    {T : Tensor 4 d₁} (hT : T ≠ 0) :
    squareCroftonSup (qte_reindexTensor e T) = squareCroftonSup T := by
  subst h
  symm
  exact c5_squareCroftonPrice_eq_of_mutual_filter T (qte_reindexTensor e T)
    (fun s => qte_permMatrix (e s)) (fun s => qte_permMatrix (e s).symm)
    hT (qte_reindexTensor_ne_zero e hT)
    (qte_localFilterAct_perm e T)
    (by rw [qte_localFilterAct_perm, qte_reindexTensor_symm])

def qte_oneMulEquiv (m : ℕ) : Fin m ≃ Fin (1 * m) where
  toFun j := finProdFinEquiv (0, j)
  invFun k := (finProdFinEquiv.symm k).2
  left_inv j := by simp only [Equiv.symm_apply_apply]
  right_inv k := by
    dsimp only
    have h1 : (finProdFinEquiv.symm k).1 = 0 := Fin.eq_zero _
    have hp : ((0 : Fin 1), (finProdFinEquiv.symm k).2) = finProdFinEquiv.symm k :=
      Prod.ext h1.symm rfl
    rw [hp, Equiv.apply_symm_apply]

def qte_mulOneEquiv (m : ℕ) : Fin m ≃ Fin (m * 1) where
  toFun j := finProdFinEquiv (j, 0)
  invFun k := (finProdFinEquiv.symm k).1
  left_inv j := by simp only [Equiv.symm_apply_apply]
  right_inv k := by
    dsimp only
    have h2 : (finProdFinEquiv.symm k).2 = 0 := Fin.eq_zero _
    have hp : ((finProdFinEquiv.symm k).1, (0 : Fin 1)) = finProdFinEquiv.symm k :=
      Prod.ext rfl h2.symm
    rw [hp, Equiv.apply_symm_apply]

def qte_mulAssocEquiv (a b c : ℕ) : Fin (a * (b * c)) ≃ Fin ((a * b) * c) where
  toFun x :=
    let p := finProdFinEquiv.symm x
    let q := finProdFinEquiv.symm p.2
    finProdFinEquiv (finProdFinEquiv (p.1, q.1), q.2)
  invFun y :=
    let p := finProdFinEquiv.symm y
    let q := finProdFinEquiv.symm p.1
    finProdFinEquiv (q.1, finProdFinEquiv (q.2, p.2))
  left_inv x := by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv y := by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]

def qte_fourSwapEquiv (a b c d : ℕ) : Fin ((a * b) * (c * d)) ≃ Fin ((a * c) * (b * d)) where
  toFun x :=
    let p := finProdFinEquiv.symm x
    let q1 := finProdFinEquiv.symm p.1
    let q2 := finProdFinEquiv.symm p.2
    finProdFinEquiv (finProdFinEquiv (q1.1, q2.1), finProdFinEquiv (q1.2, q2.2))
  invFun y :=
    let p := finProdFinEquiv.symm y
    let q1 := finProdFinEquiv.symm p.1
    let q2 := finProdFinEquiv.symm p.2
    finProdFinEquiv (finProdFinEquiv (q1.1, q2.1), finProdFinEquiv (q1.2, q2.2))
  left_inv x := by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv y := by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]

lemma qte_tensorProd_diagonal_one_left {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    tensorProd (diagonal 4 1) T = qte_reindexTensor (fun s => qte_oneMulEquiv (dim s)) T := by
  funext idx
  have hdiag : diagonal 4 1 (fun s => (finProdFinEquiv.symm (idx s)).1) = 1 := by
    have hall : ∀ s t : Fin 4, (finProdFinEquiv.symm (idx s)).1 = (finProdFinEquiv.symm (idx t)).1 :=
      fun _ _ => Subsingleton.elim _ _
    simp only [diagonal]
    exact ite_eq_left hall
  simp only [tensorProd, qte_reindexTensor, hdiag, one_mul]
  rfl

lemma qte_tensorProd_diagonal_one_right {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    tensorProd T (diagonal 4 1) = qte_reindexTensor (fun s => qte_mulOneEquiv (dim s)) T := by
  funext idx
  have hdiag : diagonal 4 1 (fun s => (finProdFinEquiv.symm (idx s)).2) = 1 := by
    have hall : ∀ s t : Fin 4, (finProdFinEquiv.symm (idx s)).2 = (finProdFinEquiv.symm (idx t)).2 :=
      fun _ _ => Subsingleton.elim _ _
    simp only [diagonal]
    exact ite_eq_left hall
  simp only [tensorProd, qte_reindexTensor, hdiag, mul_one]
  rfl

lemma qte_tensorProd_assoc {d₁ d₂ d₃ : Fin 4 → ℕ}
    (T₁ : Tensor 4 d₁) (T₂ : Tensor 4 d₂) (T₃ : Tensor 4 d₃) :
    tensorProd (tensorProd T₁ T₂) T₃ =
      qte_reindexTensor (fun s => qte_mulAssocEquiv (d₁ s) (d₂ s) (d₃ s))
        (tensorProd T₁ (tensorProd T₂ T₃)) := by
  funext idx
  simp only [tensorProd, qte_reindexTensor, qte_mulAssocEquiv, Equiv.coe_fn_symm_mk,
    Equiv.symm_apply_apply, mul_assoc]

lemma qte_tensorProd_fourSwap {d₁ d₂ d₃ d₄ : Fin 4 → ℕ}
    (T₁ : Tensor 4 d₁) (T₂ : Tensor 4 d₂) (T₃ : Tensor 4 d₃) (T₄ : Tensor 4 d₄) :
    tensorProd (tensorProd T₁ T₃) (tensorProd T₂ T₄) =
      qte_reindexTensor (fun s => qte_fourSwapEquiv (d₁ s) (d₂ s) (d₃ s) (d₄ s))
        (tensorProd (tensorProd T₁ T₂) (tensorProd T₃ T₄)) := by
  funext idx
  simp only [tensorProd, qte_reindexTensor, qte_fourSwapEquiv, Equiv.coe_fn_symm_mk,
    Equiv.symm_apply_apply]
  ring

lemma qte_tensorProd_diagonal (q₁ q₂ : ℕ) :
    tensorProd (diagonal 4 q₁) (diagonal 4 q₂) = diagonal 4 (q₁ * q₂) := by
  funext idx
  simp only [tensorProd, diagonal]
  have hiff : (∀ s t : Fin 4, idx s = idx t) ↔
      ((∀ s t : Fin 4, (finProdFinEquiv.symm (idx s)).1 = (finProdFinEquiv.symm (idx t)).1) ∧
       (∀ s t : Fin 4, (finProdFinEquiv.symm (idx s)).2 = (finProdFinEquiv.symm (idx t)).2)) := by
    constructor
    · intro h
      exact ⟨fun s t => by rw [h s t], fun s t => by rw [h s t]⟩
    · rintro ⟨h1, h2⟩ s t
      exact finProdFinEquiv.symm.injective (Prod.ext (h1 s t) (h2 s t))
  by_cases h1 : ∀ s t : Fin 4, (finProdFinEquiv.symm (idx s)).1 = (finProdFinEquiv.symm (idx t)).1
  · by_cases h2 : ∀ s t : Fin 4, (finProdFinEquiv.symm (idx s)).2 = (finProdFinEquiv.symm (idx t)).2
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mpr ⟨h1, h2⟩), one_mul]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mp h).2), mul_zero]
  · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 (hiff.mp h).1)]

lemma qte_tensorPow_diagonal_reindex (q k : ℕ) :
    ∃ e : ∀ s : Fin 4, Fin (q ^ k) ≃ Fin (powDim4 (fun _ => q) k s),
      tensorPow4 (diagonal 4 q) k = qte_reindexTensor e (diagonal 4 (q ^ k)) := by
  induction k with
  | zero => exact ⟨fun _ => Equiv.refl _, rfl⟩
  | succ k ih =>
    rcases ih with ⟨e, he⟩
    refine ⟨fun s =>
      finProdFinEquiv.symm.trans ((Equiv.prodCongr (e s) (Equiv.refl _)).trans finProdFinEquiv), ?_⟩
    change tensorProd (tensorPow4 (diagonal 4 q) k) (diagonal 4 q) = _
    rw [he, ← qte_reindexTensor_refl (diagonal 4 q), qte_reindexTensor_tensorProd,
      qte_tensorProd_diagonal]
    rfl

lemma qte_tensorPow_add_reindex {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (m n : ℕ) :
    ∃ e : ∀ s : Fin 4, Fin (powDim4 dim m s * powDim4 dim n s) ≃ Fin (powDim4 dim (m + n) s),
      tensorPow4 T (m + n) = qte_reindexTensor e (tensorProd (tensorPow4 T m) (tensorPow4 T n)) := by
  induction n with
  | zero =>
    refine ⟨fun s => (qte_mulOneEquiv (powDim4 dim m s)).symm, ?_⟩
    change tensorPow4 T m =
      qte_reindexTensor (fun s => (qte_mulOneEquiv (powDim4 dim m s)).symm)
        (tensorProd (tensorPow4 T m) (diagonal 4 1))
    rw [qte_tensorProd_diagonal_one_right, qte_reindexTensor_symm]
  | succ n ih =>
    rcases ih with ⟨e, he⟩
    refine ⟨fun s =>
      (qte_mulAssocEquiv (powDim4 dim m s) (powDim4 dim n s) (dim s)).trans
        (finProdFinEquiv.symm.trans ((Equiv.prodCongr (e s) (Equiv.refl _)).trans finProdFinEquiv)), ?_⟩
    change tensorProd (tensorPow4 T (m + n)) T =
      qte_reindexTensor _ (tensorProd (tensorPow4 T m) (tensorProd (tensorPow4 T n) T))
    rw [he, ← qte_reindexTensor_refl T, qte_reindexTensor_tensorProd,
      qte_tensorProd_assoc, qte_reindexTensor_comp]
    rfl

lemma qte_tensorPow_mul_reindex {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (m n : ℕ) :
    ∃ e : ∀ s : Fin 4, Fin (powDim4 (powDim4 dim m) n s) ≃ Fin (powDim4 dim (m * n) s),
      tensorPow4 T (m * n) = qte_reindexTensor e (tensorPow4 (tensorPow4 T m) n) := by
  induction n with
  | zero => exact ⟨fun _ => Equiv.refl _, rfl⟩
  | succ n ih =>
    rcases ih with ⟨e_ih, he_ih⟩
    rcases qte_tensorPow_add_reindex T (m * n) m with ⟨e_add, he_add⟩
    refine ⟨fun s =>
      (finProdFinEquiv.symm.trans ((Equiv.prodCongr (e_ih s) (Equiv.refl _)).trans finProdFinEquiv)).trans
        (e_add s), ?_⟩
    change tensorPow4 T (m * n + m) = _
    rw [he_add, he_ih, ← qte_reindexTensor_refl (tensorPow4 T m),
      qte_reindexTensor_tensorProd, qte_reindexTensor_comp]
    rfl

lemma qte_tensorPow_tensorProd_reindex {d₁ d₂ : Fin 4 → ℕ} (T : Tensor 4 d₁) (U : Tensor 4 d₂) (k : ℕ) :
    ∃ e : ∀ s : Fin 4, Fin (powDim4 d₁ k s * powDim4 d₂ k s) ≃ Fin (powDim4 (fun s => d₁ s * d₂ s) k s),
      tensorPow4 (tensorProd T U) k = qte_reindexTensor e (tensorProd (tensorPow4 T k) (tensorPow4 U k)) := by
  induction k with
  | zero =>
    refine ⟨fun _ => Equiv.refl _, ?_⟩
    change diagonal 4 1 = qte_reindexTensor (fun _ => Equiv.refl _) (tensorProd (diagonal 4 1) (diagonal 4 1))
    rw [qte_tensorProd_diagonal, qte_reindexTensor_refl]
  | succ k ih =>
    rcases ih with ⟨e_ih, he_ih⟩
    refine ⟨fun s =>
      (qte_fourSwapEquiv (powDim4 d₁ k s) (d₁ s) (powDim4 d₂ k s) (d₂ s)).trans
        (finProdFinEquiv.symm.trans ((Equiv.prodCongr (e_ih s) (Equiv.refl _)).trans finProdFinEquiv)), ?_⟩
    change tensorProd (tensorPow4 (tensorProd T U) k) (tensorProd T U) = _
    rw [he_ih, ← qte_reindexTensor_refl (tensorProd T U), qte_reindexTensor_tensorProd,
      qte_tensorProd_fourSwap, qte_reindexTensor_comp]
    rfl

lemma qte_squareCroftonPrice_tensorPow_add {dim : Fin 4 → ℕ} {T : Tensor 4 dim}
    (hT : T ≠ 0) (m n : ℕ) :
    squareCroftonSup (tensorPow4 T (m + n)) =
      squareCroftonSup (tensorProd (tensorPow4 T m) (tensorPow4 T n)) := by
  rcases qte_tensorPow_add_reindex T m n with ⟨e, he⟩
  rw [he]
  exact qte_squareCroftonPrice_reindex_of_eq (qte_powDim_add dim m n).symm e
    (qte_tensorProd_ne_zero (qte_tensorPow_ne_zero hT m) (qte_tensorPow_ne_zero hT n))

lemma qte_squareCroftonPrice_tensorPow_mul {dim : Fin 4 → ℕ} {T : Tensor 4 dim}
    (hT : T ≠ 0) (m n : ℕ) :
    squareCroftonSup (tensorPow4 T (m * n)) =
      squareCroftonSup (tensorPow4 (tensorPow4 T m) n) := by
  rcases qte_tensorPow_mul_reindex T m n with ⟨e, he⟩
  rw [he]
  exact qte_squareCroftonPrice_reindex_of_eq (qte_powDim_mul dim m n).symm e
    (qte_tensorPow_ne_zero (qte_tensorPow_ne_zero hT m) n)

lemma qte_squareCroftonPrice_tensorPow_tensorProd {d₁ d₂ : Fin 4 → ℕ}
    {T : Tensor 4 d₁} {U : Tensor 4 d₂} (hT : T ≠ 0) (hU : U ≠ 0) (k : ℕ) :
    squareCroftonSup (tensorPow4 (tensorProd T U) k) =
      squareCroftonSup (tensorProd (tensorPow4 T k) (tensorPow4 U k)) := by
  rcases qte_tensorPow_tensorProd_reindex T U k with ⟨e, he⟩
  rw [he]
  exact qte_squareCroftonPrice_reindex_of_eq (qte_powDim_prod d₁ d₂ k).symm e
    (qte_tensorProd_ne_zero (qte_tensorPow_ne_zero hT k) (qte_tensorPow_ne_zero hU k))

lemma qte_squareCroftonPrice_tensorPow_diagonal (q k : ℕ) (hq : 1 ≤ q) :
    squareCroftonSup (tensorPow4 (diagonal 4 q) k) =
      (k : ℝ) * (2 * Real.log (q : ℝ) / Real.log 2) := by
  rcases qte_tensorPow_diagonal_reindex q k with ⟨e, he⟩
  rw [he, qte_squareCroftonPrice_reindex_of_eq (qte_powDim_const q k).symm e
    (c4_diagonal_ne_zero 4 (q ^ k) (Nat.one_le_pow k q hq)),
    c5_squareCroftonPrice_diagonal_pow q k hq, c4_squareCroftonPrice_diagonal q hq]

def qte_piProdEquiv {n : ℕ} (d₁ d₂ : Fin n → ℕ) :
    ((s : Fin n) → Fin (d₁ s * d₂ s)) ≃
      ((s : Fin n) → Fin (d₁ s)) × ((s : Fin n) → Fin (d₂ s)) where
  toFun f := (fun s => (finProdFinEquiv.symm (f s)).1, fun s => (finProdFinEquiv.symm (f s)).2)
  invFun p := fun s => finProdFinEquiv (p.1 s, p.2 s)
  left_inv f := by funext s; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv p := by
    ext s
    · simp only [Equiv.symm_apply_apply]
    · simp only [Equiv.symm_apply_apply]

def qte_kronFilter {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (A : ∀ s : Fin n, Matrix (Fin (d₁ s)) (Fin (d₁ s)) ℂ)
    (B : ∀ s : Fin n, Matrix (Fin (d₂ s)) (Fin (d₂ s)) ℂ) :
    ∀ s : Fin n, Matrix (Fin (d₁ s * d₂ s)) (Fin (d₁ s * d₂ s)) ℂ :=
  fun s => Matrix.of fun i j =>
    A s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    B s (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

lemma qte_localFilterAct_kronFilter {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (A : ∀ s : Fin n, Matrix (Fin (d₁ s)) (Fin (d₁ s)) ℂ)
    (B : ∀ s : Fin n, Matrix (Fin (d₂ s)) (Fin (d₂ s)) ℂ)
    (T : Tensor n d₁) (U : Tensor n d₂) :
    localFilterAct (qte_kronFilter A B) (tensorProd T U) =
      tensorProd (localFilterAct A T) (localFilterAct B U) := by
  funext idx
  simp only [localFilterAct, qte_kronFilter, tensorProd, Matrix.of_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hprod := Fintype.sum_prod_type
    (fun p : ((s : Fin n) → Fin (d₁ s)) × ((s : Fin n) → Fin (d₂ s)) =>
      ((∏ s : Fin n, A s (finProdFinEquiv.symm (idx s)).1 (p.1 s)) * T p.1) *
      ((∏ s : Fin n, B s (finProdFinEquiv.symm (idx s)).2 (p.2 s)) * U p.2))
  rw [← hprod]
  refine Fintype.sum_equiv (qte_piProdEquiv d₁ d₂) _ _ (fun j => ?_)
  simp only [qte_piProdEquiv, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
  ring

def qte_filterPow {dim : Fin 4 → ℕ}
    (A : ∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ) :
    (k : ℕ) → (∀ s : Fin 4, Matrix (Fin (powDim4 dim k s)) (Fin (powDim4 dim k s)) ℂ)
  | 0 => fun _ => 1
  | k + 1 => qte_kronFilter (qte_filterPow A k) A

lemma qte_tensorPow_localFilterAct {dim : Fin 4 → ℕ}
    (A : ∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (T : Tensor 4 dim) (k : ℕ) :
    tensorPow4 (localFilterAct A T) k =
      localFilterAct (qte_filterPow A k) (tensorPow4 T k) := by
  induction k with
  | zero => exact (c4_localFilterAct_one (diagonal 4 1)).symm
  | succ k ih =>
    change tensorProd (tensorPow4 (localFilterAct A T) k) (localFilterAct A T) =
      localFilterAct (qte_kronFilter (qte_filterPow A k) A) (tensorProd (tensorPow4 T k) T)
    rw [ih]
    exact (qte_localFilterAct_kronFilter (qte_filterPow A k) A (tensorPow4 T k) T).symm

lemma qte_ne_zero_of_localFilterAct_ne_zero {n : ℕ} {dim : Fin n → ℕ}
    {A : ∀ s : Fin n, Matrix (Fin (dim s)) (Fin (dim s)) ℂ}
    {T : Tensor n dim} (hAT : localFilterAct A T ≠ 0) : T ≠ 0 := by
  intro hT
  apply hAT
  subst hT
  funext idx
  simp only [localFilterAct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

lemma qte_dim_pos_of_ne_zero {n : ℕ} {dim : Fin n → ℕ} {T : Tensor n dim} (hT : T ≠ 0) :
    ∀ s : Fin n, 1 ≤ dim s := by
  have hEx : ∃ idx, T idx ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (funext h)
  rcases hEx with ⟨idx, _⟩
  intro s
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (idx s).isLt

lemma qte_squareCroftonPrice_le_dim_bound {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) :
    squareCroftonSup T ≤ 2 * (Real.log ((∏ s : Fin 4, dim s : ℕ) : ℝ) / Real.log 2) := by
  have hpos := qte_dim_pos_of_ne_zero hT
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hEnt : ∀ U : Tensor 4 dim,
      squareCroftonEntropy U ≤ 2 * (Real.log ((∏ s : Fin 4, dim s : ℕ) : ℝ) / Real.log 2) := by
    intro U
    refine c4_squareCroftonEntropy_le_of_cut_le U _ (fun L => ?_)
    have hcard : Fintype.card ((s : L) → Fin (dim s.1)) = ∏ s ∈ L, dim s := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin]
      exact Finset.prod_coe_sort L dim
    have hle_prod : ∏ s ∈ L, dim s ≤ ∏ s : Fin 4, dim s := by
      rw [← Finset.prod_sdiff (Finset.subset_univ L)]
      exact Nat.le_mul_of_pos_left _ (Finset.prod_pos (fun s _ => hpos s))
    have hcard_pos : (0 : ℝ) < (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) := by
      rw [hcard]
      exact Nat.cast_pos.mpr (Finset.prod_pos (fun s _ => hpos s))
    have hlog_le : Real.log (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) ≤
        Real.log ((∏ s : Fin 4, dim s : ℕ) : ℝ) :=
      Real.log_le_log hcard_pos (by rw [hcard]; exact Nat.cast_le.mpr hle_prod)
    exact le_trans (c4_cutEntropy_le_log_card U L) (div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2))
  have hne : {v : ℝ | ∃ A, localInvertible A ∧ v = squareCroftonEntropy (localFilterAct A T)}.Nonempty :=
    ⟨squareCroftonEntropy (localFilterAct (fun _ => 1) T), fun _ => 1, fun _ => isUnit_one, rfl⟩
  exact csSup_le hne (fun _ ⟨A, _, hv⟩ => hv ▸ hEnt (localFilterAct A T))

noncomputable def qte_negPowPrice {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (k : ℕ) : ℝ :=
  -squareCroftonSup (tensorPow4 T k)

lemma qte_negPowPrice_subadditive {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) :
    Subadditive (qte_negPowPrice T) := by
  intro m n
  simp only [qte_negPowPrice]
  have hsup := c5_squareCroftonPrice_tensorProd_superadd
    (qte_tensorPow_ne_zero hT m) (qte_tensorPow_ne_zero hT n)
  rw [← qte_squareCroftonPrice_tensorPow_add hT m n] at hsup
  linarith

lemma qte_negPowPrice_bddBelow {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) :
    BddBelow (Set.range (fun k : ℕ => qte_negPowPrice T k / (k : ℝ))) := by
  let B : ℝ := 2 * (Real.log ((∏ s : Fin 4, dim s : ℕ) : ℝ) / Real.log 2)
  have hpos := qte_dim_pos_of_ne_zero hT
  have hB_nonneg : 0 ≤ B := by
    have h1 : (1 : ℝ) ≤ ((∏ s : Fin 4, dim s : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr (Finset.one_le_prod (fun s _ => hpos s))
    have hlog_nn : 0 ≤ Real.log ((∏ s : Fin 4, dim s : ℕ) : ℝ) := Real.log_nonneg h1
    have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos one_lt_two)
    exact mul_nonneg (by norm_num) (div_nonneg hlog_nn hlog2)
  refine ⟨-B, ?_⟩
  rintro _ ⟨k, rfl⟩
  simp only [qte_negPowPrice]
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.cast_zero, div_zero]
    linarith
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hprod_eq : (∏ s : Fin 4, powDim4 dim k s) = (∏ s : Fin 4, dim s) ^ k := by
      simp only [qte_powDim_eq_pow]
      rw [← Finset.prod_pow]
    have hbound := qte_squareCroftonPrice_le_dim_bound (qte_tensorPow_ne_zero hT k)
    rw [hprod_eq, Nat.cast_pow, Real.log_pow] at hbound
    have hmul : 2 * ((k : ℝ) * Real.log ((∏ s : Fin 4, dim s : ℕ) : ℝ) / Real.log 2) =
        (k : ℝ) * B := by
      simp only [B]
      ring
    rw [hmul] at hbound
    have hdiv : squareCroftonSup (tensorPow4 T k) / (k : ℝ) ≤ B := by
      rw [div_le_iff₀ hk_pos]
      linarith
    rw [neg_div]
    linarith

noncomputable def qte_regSquareCroftonPrice {dim : Fin 4 → ℕ} (T : Tensor 4 dim) : ℝ :=
  if h : T ≠ 0 then -(qte_negPowPrice_subadditive h).lim else 0

lemma regSquareCroftonSup_eq_internal {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    regSquareCroftonSup T = qte_regSquareCroftonPrice T := by
  unfold regSquareCroftonSup qte_regSquareCroftonPrice
  split_ifs with hT
  · rw [Subadditive.lim]
    have hset :
        { r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = squareCroftonSup (tensorPow4 T k) / (k : ℝ) } =
        -(((fun k : ℕ => qte_negPowPrice T k / (k : ℝ)) '' Set.Ici 1)) := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_neg, Set.mem_image, Set.mem_Ici, qte_negPowPrice]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, hk, by ring⟩
      · rintro ⟨k, hk, hk_eq⟩
        exact ⟨k, hk, by rw [neg_div] at hk_eq; linarith⟩
    rw [hset, Real.sSup_neg]
  · rfl

theorem qte_reg_exists {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) :
    Filter.Tendsto (fun k : ℕ => squareCroftonSup (tensorPow4 T k) / (k : ℝ))
      Filter.atTop (nhds (qte_regSquareCroftonPrice T)) := by
  have hlim := ((qte_negPowPrice_subadditive hT).tendsto_lim (qte_negPowPrice_bddBelow hT)).neg
  rw [qte_regSquareCroftonPrice, dite_eq_left_of_eq_true (eq_true hT)]
  refine hlim.congr (fun k => ?_)
  simp only [qte_negPowPrice]
  rw [neg_div, neg_neg]

theorem qte_reg_diagonal (q : ℕ) (hq : 1 ≤ q) :
    qte_regSquareCroftonPrice (diagonal 4 q) = 2 * Real.log (q : ℝ) / Real.log 2 := by
  have hlim : Filter.Tendsto
      (fun k : ℕ => squareCroftonSup (tensorPow4 (diagonal 4 q) k) / (k : ℝ))
      Filter.atTop (nhds (2 * Real.log (q : ℝ) / Real.log 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    rw [qte_squareCroftonPrice_tensorPow_diagonal q k hq, mul_div_cancel_left₀ _ hk_ne]
  exact tendsto_nhds_unique (qte_reg_exists (c4_diagonal_ne_zero 4 q hq)) hlim

theorem qte_reg_mono {dim : Fin 4 → ℕ} (T : Tensor 4 dim)
    (A : ∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hAT : localFilterAct A T ≠ 0) :
    qte_regSquareCroftonPrice (localFilterAct A T) ≤ qte_regSquareCroftonPrice T := by
  have hT := qte_ne_zero_of_localFilterAct_ne_zero hAT
  refine le_of_tendsto_of_tendsto (qte_reg_exists hAT) (qte_reg_exists hT) ?_
  refine Filter.Eventually.of_forall (fun k => ?_)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
  rw [qte_tensorPow_localFilterAct]
  exact c4_squareCroftonPrice_mono (tensorPow4 T k) (qte_filterPow A k)
    (by rw [← qte_tensorPow_localFilterAct]; exact qte_tensorPow_ne_zero hAT k)

theorem qte_reg_pow {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    qte_regSquareCroftonPrice (tensorPow4 T m) = (m : ℝ) * qte_regSquareCroftonPrice T := by
  have hm_top : Filter.Tendsto (fun k : ℕ => m * k) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun k hk => le_trans hk (Nat.le_mul_of_pos_left k hm)⟩
  have hmul_lim : Filter.Tendsto
      (fun k : ℕ => (m : ℝ) * (squareCroftonSup (tensorPow4 T (m * k)) / ((m * k : ℕ) : ℝ)))
      Filter.atTop (nhds ((m : ℝ) * qte_regSquareCroftonPrice T)) :=
    ((qte_reg_exists hT).comp hm_top).const_mul (m : ℝ)
  have hlim : Filter.Tendsto
      (fun k : ℕ => squareCroftonSup (tensorPow4 (tensorPow4 T m) k) / (k : ℝ))
      Filter.atTop (nhds ((m : ℝ) * qte_regSquareCroftonPrice T)) := by
    refine hmul_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    rw [← qte_squareCroftonPrice_tensorPow_mul hT m k, Nat.cast_mul]
    field_simp [hm_ne, hk_ne]
  exact tendsto_nhds_unique (qte_reg_exists (qte_tensorPow_ne_zero hT m)) hlim

theorem qte_reg_superadd {d₁ d₂ : Fin 4 → ℕ} {T : Tensor 4 d₁} {U : Tensor 4 d₂}
    (hT : T ≠ 0) (hU : U ≠ 0) :
    qte_regSquareCroftonPrice T + qte_regSquareCroftonPrice U ≤
      qte_regSquareCroftonPrice (tensorProd T U) := by
  refine le_of_tendsto_of_tendsto ((qte_reg_exists hT).add (qte_reg_exists hU))
    (qte_reg_exists (qte_tensorProd_ne_zero hT hU)) ?_
  refine Filter.Eventually.of_forall (fun k => ?_)
  dsimp only
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
  rw [qte_squareCroftonPrice_tensorPow_tensorProd hT hU k]
  exact c5_squareCroftonPrice_tensorProd_superadd
    (qte_tensorPow_ne_zero hT k) (qte_tensorPow_ne_zero hU k)

theorem qte_squareCroftonPrice_le_reg {dim : Fin 4 → ℕ} {T : Tensor 4 dim} (hT : T ≠ 0) :
    squareCroftonSup T ≤ qte_regSquareCroftonPrice T := by
  have hpow : ∀ k : ℕ, (k : ℝ) * squareCroftonSup T ≤ squareCroftonSup (tensorPow4 T k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, qte_squareCroftonPrice_pow_zero, le_rfl]
    | succ k ih =>
      have hsup := c5_squareCroftonPrice_tensorProd_superadd (qte_tensorPow_ne_zero hT k) hT
      change squareCroftonSup (tensorPow4 T k) + squareCroftonSup T ≤
        squareCroftonSup (tensorPow4 T (k + 1)) at hsup
      push_cast
      linarith
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (qte_reg_exists hT) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [le_div_iff₀ hk_pos]
  linarith [hpow k]

lemma qte_Bmix_ne_zero : Bmix ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ => 0)
  simp only [Bmix, Pi.zero_apply, and_self, ↓reduceIte] at h0
  norm_num at h0

lemma qte_powDim_zero (dim : Fin 4 → ℕ) :
    powDim4 dim 0 = fun _ => 1 := rfl

lemma c7_sqrt_two_bounds :
    (14142 : ℝ) / 10000 < Real.sqrt 2 ∧ Real.sqrt 2 < (14143 : ℝ) / 10000 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

lemma c7_log_three_bounds :
    (10985 : ℝ) / 10000 < Real.log 3 ∧ Real.log 3 < (10987 : ℝ) / 10000 := by
  have h1 : Real.log ((531441 : ℝ) / 524288) ≤ (531441 : ℝ) / 524288 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((524288 : ℝ) / 531441) ≤ (524288 : ℝ) / 531441 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog1 : Real.log ((531441 : ℝ) / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [show (531441 : ℝ) / 524288 = (3 : ℝ) ^ 12 / (2 : ℝ) ^ 19 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog2 : Real.log ((524288 : ℝ) / 531441) = -Real.log ((531441 : ℝ) / 524288) := by
    rw [← Real.log_inv, inv_div]
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  constructor <;> linarith

lemma c7_log_five_bounds :
    (16088 : ℝ) / 10000 < Real.log 5 ∧ Real.log 5 < (16100 : ℝ) / 10000 := by
  have h1 : Real.log ((81 : ℝ) / 80) ≤ (81 : ℝ) / 80 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((80 : ℝ) / 81) ≤ (80 : ℝ) / 81 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog1 : Real.log ((81 : ℝ) / 80) = 4 * Real.log 3 - Real.log 5 - 4 * Real.log 2 := by
    rw [show (81 : ℝ) / 80 = (3 : ℝ) ^ 4 / (5 * (2 : ℝ) ^ 4) by norm_num,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog2 : Real.log ((80 : ℝ) / 81) = -Real.log ((81 : ℝ) / 80) := by
    rw [← Real.log_inv, inv_div]
  have ⟨hl3a, hl3b⟩ := c7_log_three_bounds
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  constructor <;> linarith

lemma c7_neg_mul_log_le (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    -(x * Real.log x) ≤ a - (1 + Real.log a) * x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp only [zero_mul, neg_zero, mul_zero, sub_zero]
    exact ha.le
  · have h := Real.log_le_sub_one_of_pos (div_pos ha hxpos)
    rw [Real.log_div ha.ne' hxpos.ne'] at h
    have hm := mul_le_mul_of_nonneg_left h hxpos.le
    have hmul : x * (a / x - 1) = a - x := by field_simp
    linarith

lemma c7_binary_gibbs (q t : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -(t * Real.log t + (1 - t) * Real.log (1 - t)) ≤
      -(t * Real.log q + (1 - t) * Real.log (1 - q)) := by
  have h1 := c7_neg_mul_log_le q t hq0 ht0
  have h2 := c7_neg_mul_log_le (1 - q) (1 - t) (by linarith) (by linarith)
  linarith

lemma c7_hasDerivAt_eq {f g : ℝ → ℝ} {f' g' t : ℝ}
    (h : HasDerivAt f f' t) (hf : f = g) (hd : f' = g') : HasDerivAt g g' t := by
  subst hf
  subst hd
  exact h

lemma c7_binary_entropy_le_purity_1d (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -(x * Real.log x + (1 - x) * Real.log (1 - x)) ≤
      Real.log 2 - (1 / 2) * (2 * x - 1) ^ 2 := by
  let g : ℝ → ℝ := fun t =>
    Real.log 2 - (1 / 2) * (2 * t - 1) ^ 2 + t * Real.log t + (1 - t) * Real.log (1 - t)
  let g' : ℝ → ℝ := fun t => Real.log t - Real.log (1 - t) - 4 * t + 2
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd_lin : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t :=
      c7_hasDerivAt_eq (((hasDerivAt_id' t).const_mul 2).sub (hasDerivAt_const t (1 : ℝ)))
        (by funext s; rfl) (by ring)
    have hd_sq : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * (2 * s - 1) ^ 2) (4 * t - 2) t :=
      c7_hasDerivAt_eq ((hd_lin.pow 2).const_mul (1 / 2 : ℝ))
        (by funext s; rfl) (by norm_num; ring)
    have hd_sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      c7_hasDerivAt_eq ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))
        (by funext s; rfl) (by ring)
    have hd_l1 : HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log t + 1) t :=
      c7_hasDerivAt_eq ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.1.ne'))
        (by funext s; rfl)
        (by have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.1.ne'; linear_combination hinv)
    have hd_l2 : HasDerivAt (fun s : ℝ => (1 - s) * Real.log (1 - s)) (-Real.log (1 - t) - 1) t :=
      c7_hasDerivAt_eq (hd_sub.mul ((Real.hasDerivAt_log h1t.ne').comp t hd_sub))
        (by funext s; rfl)
        (by
          dsimp only [Function.comp_apply]
          have hinv : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ h1t.ne'
          linear_combination -hinv)
    exact c7_hasDerivAt_eq ((((hasDerivAt_const t (Real.log 2)).sub hd_sq).add hd_l1).add hd_l2)
      (by funext s; rfl) (by ring)
  have hg'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (t⁻¹ + (1 - t)⁻¹ - 4) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd_sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      c7_hasDerivAt_eq ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))
        (by funext s; rfl) (by ring)
    have hd_l2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-(1 - t)⁻¹) t :=
      c7_hasDerivAt_eq ((Real.hasDerivAt_log h1t.ne').comp t hd_sub)
        (by funext s; rfl) (by ring)
    have hd_lin : HasDerivAt (fun s : ℝ => 4 * s) 4 t :=
      c7_hasDerivAt_eq ((hasDerivAt_id' t).const_mul 4)
        (by funext s; rfl) (by ring)
    exact c7_hasDerivAt_eq
      ((((Real.hasDerivAt_log ht.1.ne').sub hd_l2).sub hd_lin).add (hasDerivAt_const t (2 : ℝ)))
      (by funext s; rfl) (by ring)
  have hg'_mono : MonotoneOn g' (Set.Ioo (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · exact fun t ht => (hg'_deriv t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun t ht => (hg'_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro t ht
      rw [(hg'_deriv t ht).deriv]
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hprod : 0 < t * (1 - t) := mul_pos ht.1 h1t
      have hnum : (t⁻¹ + (1 - t)⁻¹ - 4) * (t * (1 - t)) = (1 - 2 * t) ^ 2 := by
        field_simp [ht.1.ne', h1t.ne']
        ring
      exact nonneg_of_mul_nonneg_left (by rw [hnum]; exact sq_nonneg _) hprod
  have hg'_half : g' (1 / 2) = 0 := by dsimp only [g']; norm_num
  have hg_half : g (1 / 2) = 0 := by
    dsimp only [g]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show Real.log ((1 : ℝ) / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
    ring
  have hg_nonneg : 0 ≤ g x := by
    rcases hx0.eq_or_lt with rfl | hxpos
    · dsimp only [g]
      rw [show (1 / 2 : ℝ) * (2 * 0 - 1) ^ 2 = 1 / 2 by norm_num]
      simp only [zero_mul, sub_zero, Real.log_one, mul_zero, add_zero]
      linarith [Real.log_two_gt_d9]
    · rcases hx1.eq_or_lt with rfl | hxlt1
      · dsimp only [g]
        rw [show (1 / 2 : ℝ) * (2 * 1 - 1) ^ 2 = 1 / 2 by norm_num]
        simp only [Real.log_one, mul_zero, sub_self, zero_mul, add_zero]
        linarith [Real.log_two_gt_d9]
      · by_cases hhalf : x ≤ 1 / 2
        · have hanti : AntitoneOn g (Set.Ioc (0 : ℝ) (1 / 2)) := by
            apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / 2))
            · exact fun t ht => (hg_deriv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
            · rw [interior_Ioc]
              exact fun t ht => (hg_deriv t ⟨ht.1, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
            · rw [interior_Ioc]
              intro t ht
              rw [(hg_deriv t ⟨ht.1, by linarith [ht.2]⟩).deriv, ← hg'_half]
              exact hg'_mono ⟨ht.1, by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩ ht.2.le
          have := hanti ⟨hxpos, hhalf⟩ ⟨by norm_num, le_rfl⟩ hhalf
          linarith
        · have hmono : MonotoneOn g (Set.Ico (1 / 2 : ℝ) 1) := by
            apply monotoneOn_of_deriv_nonneg (convex_Ico (1 / 2) 1)
            · exact fun t ht => (hg_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt
            · rw [interior_Ico]
              exact fun t ht => (hg_deriv t ⟨by linarith [ht.1], ht.2⟩).differentiableAt.differentiableWithinAt
            · rw [interior_Ico]
              intro t ht
              rw [(hg_deriv t ⟨by linarith [ht.1], ht.2⟩).deriv, ← hg'_half]
              exact hg'_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1.le
          have := hmono ⟨le_rfl, by norm_num⟩ ⟨by linarith, hxlt1⟩ (by linarith)
          linarith
  dsimp only [g] at hg_nonneg
  linarith

lemma c7_entropy2_le_purity (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    -∑ i : Fin 2, p i * Real.log (p i) / Real.log 2 ≤
      1 - (1 / (2 * Real.log 2)) * (2 * (∑ i : Fin 2, (p i) ^ 2) - 1) := by
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Finset.sum_div, ← neg_div, div_le_iff₀ hl2pos]
  simp only [Fin.sum_univ_two] at hsum ⊢
  have hp1 : p 1 = 1 - p 0 := by linarith
  have h1d := c7_binary_entropy_le_purity_1d (p 0) (hp 0) (by linarith [hp 1])
  rw [hp1]
  have hrhs : (1 - 1 / (2 * Real.log 2) * (2 * (p 0 ^ 2 + (1 - p 0) ^ 2) - 1)) * Real.log 2 =
      Real.log 2 - (1 / 2) * (2 * p 0 - 1) ^ 2 := by
    field_simp [hl2pos.ne']
    ring
  linarith

lemma c7_entropy4_1d_env (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 13 / 20) :
    -(x * Real.log x) + (12 / 5 * Real.log 2) * x ^ 2 ≤
      (191 / 100 * Real.log 2) * x + (181 / 1000) * Real.log 2 := by
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have ⟨hl3a, hl3b⟩ := c7_log_three_bounds
  have ⟨_hl5a, hl5b⟩ := c7_log_five_bounds
  by_cases h1 : x ≤ 7 / 50
  · have hb := c7_neg_mul_log_le (1 / 8) x (by norm_num) hx0
    have hl : Real.log ((1 : ℝ) / 8) = -3 * Real.log 2 := by
      rw [show (1 : ℝ) / 8 = ((2 : ℝ) ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      push_cast; ring
    rw [hl] at hb
    have hsq : x ^ 2 ≤ (7 / 50 : ℝ) * x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 12 / 5 * Real.log 2)]
  · by_cases h2 : x ≤ 37 / 200
    · have hb := c7_neg_mul_log_le (1 / 6) x (by norm_num) hx0
      have hl : Real.log ((1 : ℝ) / 6) = -(Real.log 2 + Real.log 3) := by
        rw [show (1 : ℝ) / 6 = ((2 : ℝ) * 3)⁻¹ by norm_num, Real.log_inv,
          Real.log_mul (by positivity) (by positivity)]
      rw [hl] at hb
      have hsq : x ^ 2 ≤ (7 / 50 + 37 / 200 : ℝ) * x - (7 / 50) * (37 / 200) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 12 / 5 * Real.log 2)]
    · by_cases h3 : x ≤ 23 / 100
      · have hb := c7_neg_mul_log_le (1 / 5) x (by norm_num) hx0
        have hl : Real.log ((1 : ℝ) / 5) = -Real.log 5 := by rw [one_div, Real.log_inv]
        rw [hl] at hb
        have hsq : x ^ 2 ≤ (37 / 200 + 23 / 100 : ℝ) * x - (37 / 200) * (23 / 100) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 12 / 5 * Real.log 2)]
      · by_cases h4 : x ≤ 17 / 50
        · have hb := c7_neg_mul_log_le (1 / 4) x (by norm_num) hx0
          have hl : Real.log ((1 : ℝ) / 4) = -2 * Real.log 2 := by
            rw [show (1 : ℝ) / 4 = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
            push_cast; ring
          rw [hl] at hb
          have hsq : x ^ 2 ≤ (23 / 100 + 17 / 50 : ℝ) * x - (23 / 100) * (17 / 50) := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 12 / 5 * Real.log 2)]
        · by_cases h5 : x ≤ 12 / 25
          · have hb := c7_neg_mul_log_le (3 / 8) x (by norm_num) hx0
            have hl : Real.log ((3 : ℝ) / 8) = Real.log 3 - 3 * Real.log 2 := by
              rw [show (3 : ℝ) / 8 = 3 / (2 : ℝ) ^ 3 by norm_num,
                Real.log_div (by positivity) (by positivity), Real.log_pow]
              push_cast; ring
            rw [hl] at hb
            have hsq : x ^ 2 ≤ (17 / 50 + 12 / 25 : ℝ) * x - (17 / 50) * (12 / 25) := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 12 / 5 * Real.log 2)]
          · by_cases h6 : x ≤ 29 / 50
            · have hb := c7_neg_mul_log_le (1 / 2) x (by norm_num) hx0
              have hl : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
              rw [hl] at hb
              have hsq : x ^ 2 ≤ (12 / 25 + 29 / 50 : ℝ) * x - (12 / 25) * (29 / 50) := by nlinarith
              nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 12 / 5 * Real.log 2)]
            · have hb := c7_neg_mul_log_le (2 / 3) x (by norm_num) hx0
              have hl : Real.log ((2 : ℝ) / 3) = Real.log 2 - Real.log 3 :=
                Real.log_div (by positivity) (by positivity)
              rw [hl] at hb
              have hsq : x ^ 2 ≤ (29 / 50 + 13 / 20 : ℝ) * x - (29 / 50) * (13 / 20) := by nlinarith
              nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 12 / 5 * Real.log 2)]

lemma c7_entropy4_hi_env (t : ℝ) (ht0 : 13 / 20 ≤ t) (ht1 : t ≤ 1) :
    -(t * Real.log t + (1 - t) * Real.log (1 - t)) + (1 - t) * Real.log 3 +
      (12 / 5 * Real.log 2) * (t ^ 2 + (1 - t) ^ 2 / 3) ≤
      (2634 / 1000) * Real.log 2 := by
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have ⟨_hl3a, hl3b⟩ := c7_log_three_bounds
  have ⟨_hl5a, hl5b⟩ := c7_log_five_bounds
  have hquad : (12 / 5 * Real.log 2) * (t ^ 2 + (1 - t) ^ 2 / 3) =
      (16 / 5 * Real.log 2) * t ^ 2 - (8 / 5 * Real.log 2) * t + (4 / 5 * Real.log 2) := by ring
  rw [hquad]
  by_cases h1 : t ≤ 37 / 50
  · have hb := c7_binary_gibbs (2 / 3) t (by norm_num) (by norm_num) (by linarith) ht1
    have hl1 : Real.log ((2 : ℝ) / 3) = Real.log 2 - Real.log 3 :=
      Real.log_div (by positivity) (by positivity)
    have hl2 : Real.log (1 - (2 : ℝ) / 3) = -Real.log 3 := by
      rw [show (1 : ℝ) - 2 / 3 = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hl1, hl2] at hb
    have hsq : t ^ 2 ≤ (13 / 20 + 37 / 50 : ℝ) * t - (13 / 20) * (37 / 50) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 16 / 5 * Real.log 2)]
  · by_cases h2 : t ≤ 43 / 50
    · have hb := c7_binary_gibbs (4 / 5) t (by norm_num) (by norm_num) (by linarith) ht1
      have hl1 : Real.log ((4 : ℝ) / 5) = 2 * Real.log 2 - Real.log 5 := by
        rw [show (4 : ℝ) / 5 = (2 : ℝ) ^ 2 / 5 by norm_num,
          Real.log_div (by positivity) (by positivity), Real.log_pow]
        push_cast; ring
      have hl2 : Real.log (1 - (4 : ℝ) / 5) = -Real.log 5 := by
        rw [show (1 : ℝ) - 4 / 5 = (5 : ℝ)⁻¹ by norm_num, Real.log_inv]
      rw [hl1, hl2] at hb
      have hsq : t ^ 2 ≤ (37 / 50 + 43 / 50 : ℝ) * t - (37 / 50) * (43 / 50) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 16 / 5 * Real.log 2)]
    · have hb := c7_binary_gibbs (8 / 9) t (by norm_num) (by norm_num) (by linarith) ht1
      have hl1 : Real.log ((8 : ℝ) / 9) = 3 * Real.log 2 - 2 * Real.log 3 := by
        rw [show (8 : ℝ) / 9 = (2 : ℝ) ^ 3 / (3 : ℝ) ^ 2 by norm_num,
          Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      have hl2 : Real.log (1 - (8 : ℝ) / 9) = -2 * Real.log 3 := by
        rw [show (1 : ℝ) - 8 / 9 = ((3 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
        push_cast; ring
      rw [hl1, hl2] at hb
      have hsq : t ^ 2 ≤ (43 / 50 + 1 : ℝ) * t - (43 / 50) * 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 16 / 5 * Real.log 2)]

lemma c7_entropy4_tangent (a q : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 7 / 60)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 7 / 20) :
    -(q * Real.log q) + (12 / 5 * Real.log 2) * q ^ 2 ≤
      (-(a * Real.log a) + (12 / 5 * Real.log 2) * a ^ 2) +
      (-Real.log a - 1 + 2 * (12 / 5 * Real.log 2) * a) * (q - a) := by
  let c : ℝ := 12 / 5 * Real.log 2
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hc_lt : 2 * c < 333 / 100 := by dsimp only [c]; linarith
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  rcases hq0.eq_or_lt with rfl | hqpos
  · have hlhs : -(0 * Real.log 0) + c * (0 : ℝ) ^ 2 = 0 := by
      simp only [zero_mul, neg_zero, sq, mul_zero, add_zero]
    have hrhs :
        (-(a * Real.log a) + c * a ^ 2) + (-Real.log a - 1 + 2 * c * a) * (0 - a) =
        a * (1 - c * a) := by ring
    change -(0 * Real.log 0) + c * (0 : ℝ) ^ 2 ≤
      (-(a * Real.log a) + c * a ^ 2) + (-Real.log a - 1 + 2 * c * a) * (0 - a)
    rw [hlhs, hrhs]
    have h1ca : 0 ≤ 1 - c * a := by nlinarith
    exact mul_nonneg ha0.le h1ca
  · let h : ℝ → ℝ := fun t => t * (Real.log t - Real.log a) - (t - a) - c * (t - a) ^ 2
    have hh_deriv : ∀ t : ℝ, 0 < t → HasDerivAt h (Real.log t - Real.log a - 2 * c * (t - a)) t := by
      intro t ht
      have hd1 : HasDerivAt (fun s : ℝ => s * (Real.log s - Real.log a))
          (Real.log t - Real.log a + 1) t :=
        c7_hasDerivAt_eq
          ((hasDerivAt_id' t).mul ((Real.hasDerivAt_log ht.ne').sub (hasDerivAt_const t (Real.log a))))
          (by funext s; rfl)
          (by
            simp only [Pi.sub_apply]
            have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
            linear_combination hinv)
      have hd2 : HasDerivAt (fun s : ℝ => s - a) 1 t :=
        c7_hasDerivAt_eq ((hasDerivAt_id' t).sub (hasDerivAt_const t a))
          (by funext s; rfl) (by ring)
      have hd3 : HasDerivAt (fun s : ℝ => c * (s - a) ^ 2) (2 * c * (t - a)) t :=
        c7_hasDerivAt_eq ((hd2.pow 2).const_mul c)
          (by funext s; rfl) (by norm_num; ring)
      exact c7_hasDerivAt_eq ((hd1.sub hd2).sub hd3) (by funext s; rfl) (by ring)
    have hh_a : h a = 0 := by dsimp only [h]; ring
    have hh_nonneg : 0 ≤ h q := by
      by_cases hqa : q ≤ a
      · have hanti : AntitoneOn h (Set.Ioc (0 : ℝ) a) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 a)
          · exact fun t ht => (hh_deriv t ht.1).continuousAt.continuousWithinAt
          · rw [interior_Ioc]
            exact fun t ht => (hh_deriv t ht.1).differentiableAt.differentiableWithinAt
          · rw [interior_Ioc]
            intro t ht
            rw [(hh_deriv t ht.1).deriv]
            have hl := Real.log_le_sub_one_of_pos (div_pos ht.1 ha0)
            rw [Real.log_div ht.1.ne' ha0.ne'] at hl
            have hm := mul_le_mul_of_nonneg_left hl ha0.le
            have hmul : a * (t / a - 1) = t - a := by field_simp [ha0.ne']
            rw [hmul] at hm
            have h2ca : 2 * c * a ≤ 1 := by nlinarith
            have hta : 0 ≤ a - t := by linarith [ht.2]
            have hstep : t - a ≤ a * (2 * c * (t - a)) := by nlinarith
            nlinarith
        have hle := hanti ⟨hqpos, hqa⟩ ⟨ha0, le_rfl⟩ hqa
        linarith
      · have hmono : MonotoneOn h (Set.Icc a (7 / 20)) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc a (7 / 20))
          · exact fun t ht => (hh_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
          · rw [interior_Icc]
            exact fun t ht => (hh_deriv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
          · rw [interior_Icc]
            intro t ht
            have ht0 : 0 < t := by linarith [ht.1]
            rw [(hh_deriv t ht0).deriv]
            by_cases htq : t ≤ 1 / 4
            · have hl := Real.log_le_sub_one_of_pos (div_pos ha0 ht0)
              rw [Real.log_div ha0.ne' ht0.ne'] at hl
              have hm := mul_le_mul_of_nonneg_left hl ht0.le
              have hmul : t * (a / t - 1) = a - t := by field_simp [ht0.ne']
              rw [hmul] at hm
              have h2ct : 2 * c * t ≤ 1 := by nlinarith
              have hta : 0 ≤ t - a := by linarith [ht.1]
              have hstep : t * (2 * c * (t - a)) ≤ t - a := by nlinarith
              nlinarith
            · have hl1 := Real.log_le_sub_one_of_pos (div_pos ha0 (by norm_num : (0 : ℝ) < 1 / 4))
              rw [Real.log_div ha0.ne' (by norm_num)] at hl1
              have hdiv1 : a / (1 / 4 : ℝ) = 4 * a := by ring
              rw [hdiv1] at hl1
              have h1 : 1 - 4 * a ≤ Real.log (1 / 4 : ℝ) - Real.log a := by linarith
              have hl2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 4) ht0)
              rw [Real.log_div (by norm_num) ht0.ne'] at hl2
              have hm2 := mul_le_mul_of_nonneg_left hl2 ht0.le
              have hmul2 : t * ((1 / 4 : ℝ) / t - 1) = 1 / 4 - t := by field_simp [ht0.ne']
              rw [hmul2] at hm2
              have hlog2_pos : 0 ≤ Real.log t - Real.log (1 / 4 : ℝ) := by nlinarith
              have h2 : t - 1 / 4 ≤ (7 / 20 : ℝ) * (Real.log t - Real.log (1 / 4 : ℝ)) := by
                nlinarith [ht.2]
              have h2' : (20 / 7 : ℝ) * (t - 1 / 4) ≤ Real.log t - Real.log (1 / 4 : ℝ) := by
                linarith
              have hsum_log :
                  (1 - 4 * a) + (20 / 7 : ℝ) * (t - 1 / 4) ≤ Real.log t - Real.log a := by
                linarith
              have hmul_c : 2 * c * (t - a) ≤ (333 / 100 : ℝ) * (t - a) := by
                nlinarith [ht.1]
              linarith [ht.2]
        have hle := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, hq1⟩ (by linarith)
        linarith
    have hdiff :
        ((-(a * Real.log a) + c * a ^ 2) + (-Real.log a - 1 + 2 * c * a) * (q - a)) -
        (-(q * Real.log q) + c * q ^ 2) = h q := by
      dsimp only [h]; ring
    change -(q * Real.log q) + c * q ^ 2 ≤
      (-(a * Real.log a) + c * a ^ 2) + (-Real.log a - 1 + 2 * c * a) * (q - a)
    linarith

lemma c7_entropy4_le_purity (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    -∑ i : Fin 4, p i * Real.log (p i) / Real.log 2 ≤
      (2634 / 1000 : ℝ) - (12 / 5) * ∑ i : Fin 4, (p i) ^ 2 := by
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Finset.sum_div, ← neg_div, div_le_iff₀ hl2pos]
  by_cases hall : ∀ i : Fin 4, p i ≤ 13 / 20
  · have hstep : ∑ i : Fin 4, (-(p i * Real.log (p i)) + (12 / 5 * Real.log 2) * (p i) ^ 2) ≤
        ∑ i : Fin 4, ((191 / 100 * Real.log 2) * p i + (181 / 1000) * Real.log 2) :=
      Finset.sum_le_sum fun i _ => c7_entropy4_1d_env (p i) (hp i) (hall i)
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hstep
    rw [hsum] at hstep
    push_cast at hstep
    have hmul :
        (2634 / 1000 - (12 / 5) * ∑ i : Fin 4, (p i) ^ 2) * Real.log 2 =
        (191 / 100 * Real.log 2) * 1 + (4 : ℝ) * ((181 / 1000) * Real.log 2) -
        (12 / 5 * Real.log 2) * ∑ i : Fin 4, (p i) ^ 2 := by ring
    linarith
  · simp only [not_forall, not_le] at hall
    rcases hall with ⟨i, hi⟩
    have hsplit_sum : p i + ∑ j ∈ Finset.univ.erase i, p j = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum]
    have hrem_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, p j :=
      Finset.sum_nonneg fun j _ => hp j
    have hpi_le : p i ≤ 1 := by linarith
    have hcard : (Finset.univ.erase i : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hrem_eq : ∑ j ∈ Finset.univ.erase i, p j = 1 - p i := by linarith
    have hsplit_ent : -(∑ j : Fin 4, p j * Real.log (p j)) =
        -(p i * Real.log (p i)) + ∑ j ∈ Finset.univ.erase i, -(p j * Real.log (p j)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_neg_distrib]
      ring
    have hsplit_sq : ∑ j : Fin 4, (p j) ^ 2 = (p i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (p j) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rcases hpi_le.eq_or_lt with hpi1 | hpi_lt
    · have hzero : ∀ j ∈ Finset.univ.erase i, p j = 0 := by
        intro j hj
        have hle : p j ≤ ∑ k ∈ Finset.univ.erase i, p k :=
          Finset.single_le_sum (fun k _ => hp k) hj
        linarith [hp j]
      have h1 : ∑ j ∈ Finset.univ.erase i, -(p j * Real.log (p j)) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hzero j hj]; simp only [zero_mul, neg_zero]
      have h2 : ∑ j ∈ Finset.univ.erase i, (p j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hzero j hj]; norm_num
      rw [hsplit_ent, hsplit_sq, h1, h2, hpi1]
      simp only [Real.log_one, mul_zero, neg_zero, add_zero, one_pow]
      nlinarith
    · have h1mt : 0 < 1 - p i := by linarith
      let a : ℝ := (1 - p i) / 3
      let c : ℝ := 12 / 5 * Real.log 2
      have ha0 : 0 < a := by dsimp only [a]; positivity
      have ha1 : a ≤ 7 / 60 := by dsimp only [a]; linarith
      have hsum_ub :
          ∑ j ∈ Finset.univ.erase i, (-(p j * Real.log (p j)) + c * (p j) ^ 2) ≤
          ∑ j ∈ Finset.univ.erase i,
            ((-(a * Real.log a) + c * a ^ 2) + (-Real.log a - 1 + 2 * c * a) * (p j - a)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hpj_le : p j ≤ 7 / 20 := by
          have hle : p j ≤ ∑ k ∈ Finset.univ.erase i, p k :=
            Finset.single_le_sum (fun k _ => hp k) hj
          linarith
        exact c7_entropy4_tangent a (p j) ha0 ha1 (hp j) hpj_le
      have hrhs_eq :
          ∑ j ∈ Finset.univ.erase i,
            ((-(a * Real.log a) + c * a ^ 2) + (-Real.log a - 1 + 2 * c * a) * (p j - a)) =
          -((1 - p i) * Real.log (1 - p i)) + (1 - p i) * Real.log 3 +
            c * ((1 - p i) ^ 2 / 3) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_sub_distrib, hrem_eq, Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        have hdiff0 : 1 - p i - (3 : ℝ) * a = 0 := by dsimp only [a]; ring
        rw [hdiff0, mul_zero, add_zero]
        have hlog_a : Real.log a = Real.log (1 - p i) - Real.log 3 := by
          dsimp only [a]
          exact Real.log_div h1mt.ne' (by positivity)
        rw [hlog_a]
        dsimp only [a]
        ring
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrhs_eq] at hsum_ub
      have hhi := c7_entropy4_hi_env (p i) hi.le hpi_le
      have hring :
          (2634 / 1000 - (12 / 5) * ((p i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (p j) ^ 2)) * Real.log 2 =
          (2634 / 1000) * Real.log 2 - c * (p i) ^ 2 - c * ∑ j ∈ Finset.univ.erase i, (p j) ^ 2 := by
        dsimp only [c]; ring
      have hhi' :
          -(p i * Real.log (p i)) - ((1 - p i) * Real.log (1 - p i)) + (1 - p i) * Real.log 3 +
            c * (p i) ^ 2 + c * ((1 - p i) ^ 2 / 3) ≤ (2634 / 1000) * Real.log 2 := by
        rw [show (12 / 5 * Real.log 2) * ((p i) ^ 2 + (1 - p i) ^ 2 / 3) =
              c * (p i) ^ 2 + c * ((1 - p i) ^ 2 / 3) by dsimp only [c]; ring] at hhi
        linarith
      rw [hsplit_ent, hsplit_sq, hring]
      linarith

lemma c7_square_crofton_le_of_purity_lower
    (p0 p1 p2 p3 : Fin 2 → ℝ) (q01 q12 : Fin 4 → ℝ)
    (hp0 : ∀ i, 0 ≤ p0 i) (hs0 : ∑ i, p0 i = 1)
    (hp1 : ∀ i, 0 ≤ p1 i) (hs1 : ∑ i, p1 i = 1)
    (hp2 : ∀ i, 0 ≤ p2 i) (hs2 : ∑ i, p2 i = 1)
    (hp3 : ∀ i, 0 ≤ p3 i) (hs3 : ∑ i, p3 i = 1)
    (hq01 : ∀ i, 0 ≤ q01 i) (hs01 : ∑ i, q01 i = 1)
    (hq12 : ∀ i, 0 ≤ q12 i) (hs12 : ∑ i, q12 i = 1)
    (hQ : (1995 : ℝ) / 1000 ≤
      (1 / Real.log 2) * (1 - Real.sqrt 2 / 2) *
        ((∑ i, (p0 i) ^ 2) + (∑ i, (p1 i) ^ 2) + (∑ i, (p2 i) ^ 2) + (∑ i, (p3 i) ^ 2)) +
      (12 / 5) * (Real.sqrt 2 - 1) * ((∑ i, (q01 i) ^ 2) + (∑ i, (q12 i) ^ 2))) :
    (1 - Real.sqrt 2 / 2) *
      ((-∑ i, p0 i * Real.log (p0 i) / Real.log 2) +
       (-∑ i, p1 i * Real.log (p1 i) / Real.log 2) +
       (-∑ i, p2 i * Real.log (p2 i) / Real.log 2) +
       (-∑ i, p3 i * Real.log (p3 i) / Real.log 2)) +
    (Real.sqrt 2 - 1) *
      ((-∑ i, q01 i * Real.log (q01 i) / Real.log 2) +
       (-∑ i, q12 i * Real.log (q12 i) / Real.log 2)) ≤ (221 : ℝ) / 100 := by
  have ⟨hs2a, hs2b⟩ := c7_sqrt_two_bounds
  have hl2a := Real.log_two_gt_d9
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw1 : 0 < 1 - Real.sqrt 2 / 2 := by linarith
  have hw2 : 0 < Real.sqrt 2 - 1 := by linarith
  have h0 := c7_entropy2_le_purity p0 hp0 hs0
  have h1 := c7_entropy2_le_purity p1 hp1 hs1
  have h2 := c7_entropy2_le_purity p2 hp2 hs2
  have h3 := c7_entropy2_le_purity p3 hp3 hs3
  have h01 := c7_entropy4_le_purity q01 hq01 hs01
  have h12 := c7_entropy4_le_purity q12 hq12 hs12
  have hinv_eq : (1 / Real.log 2 : ℝ) = 2 * (1 / (2 * Real.log 2)) := by
    field_simp [hl2pos.ne']
  have hinv_ub : 1 / (2 * Real.log 2) < (7214 : ℝ) / 10000 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hsum1 :
      (-∑ i, p0 i * Real.log (p0 i) / Real.log 2) +
      (-∑ i, p1 i * Real.log (p1 i) / Real.log 2) +
      (-∑ i, p2 i * Real.log (p2 i) / Real.log 2) +
      (-∑ i, p3 i * Real.log (p3 i) / Real.log 2) ≤
      4 * (1 + 1 / (2 * Real.log 2)) -
      (1 / Real.log 2) *
        ((∑ i, (p0 i) ^ 2) + (∑ i, (p1 i) ^ 2) + (∑ i, (p2 i) ^ 2) + (∑ i, (p3 i) ^ 2)) := by
    rw [hinv_eq]
    linarith
  have hsum2 :
      (-∑ i, q01 i * Real.log (q01 i) / Real.log 2) +
      (-∑ i, q12 i * Real.log (q12 i) / Real.log 2) ≤
      2 * (2634 / 1000 : ℝ) - (12 / 5) * ((∑ i, (q01 i) ^ 2) + (∑ i, (q12 i) ^ 2)) := by
    linarith
  have hm1 := mul_le_mul_of_nonneg_left hsum1 hw1.le
  have hm2 := mul_le_mul_of_nonneg_left hsum2 hw2.le
  have hring1 :
      (1 - Real.sqrt 2 / 2) *
        (4 * (1 + 1 / (2 * Real.log 2)) -
         (1 / Real.log 2) *
           ((∑ i, (p0 i) ^ 2) + (∑ i, (p1 i) ^ 2) + (∑ i, (p2 i) ^ 2) + (∑ i, (p3 i) ^ 2))) =
      4 * (1 - Real.sqrt 2 / 2) * (1 + 1 / (2 * Real.log 2)) -
      (1 / Real.log 2) * (1 - Real.sqrt 2 / 2) *
        ((∑ i, (p0 i) ^ 2) + (∑ i, (p1 i) ^ 2) + (∑ i, (p2 i) ^ 2) + (∑ i, (p3 i) ^ 2)) := by
    ring
  have hring2 :
      (Real.sqrt 2 - 1) *
        (2 * (2634 / 1000 : ℝ) - (12 / 5) * ((∑ i, (q01 i) ^ 2) + (∑ i, (q12 i) ^ 2))) =
      2 * (Real.sqrt 2 - 1) * (2634 / 1000 : ℝ) -
      (12 / 5) * (Real.sqrt 2 - 1) * ((∑ i, (q01 i) ^ 2) + (∑ i, (q12 i) ^ 2)) := by
    ring
  rw [hring1] at hm1
  rw [hring2] at hm2
  nlinarith

lemma c8_log_two_bounds :
    (6931 : ℝ) / 10000 < Real.log 2 ∧ Real.log 2 < (6932 : ℝ) / 10000 := by
  constructor
  · have h := Real.log_two_gt_d9
    linarith
  · have h := Real.log_two_lt_d9
    linarith

lemma c8_purity_weight_bounds :
    (4225 : ℝ) / 10000 < (1 / Real.log 2) * (1 - Real.sqrt 2 / 2) ∧
    (9940 : ℝ) / 10000 < (12 / 5 : ℝ) * (Real.sqrt 2 - 1) := by
  have h2 := c8_log_two_bounds
  have hs := c7_sqrt_two_bounds
  have hlog_pos : (0 : ℝ) < Real.log 2 := by linarith
  constructor
  · have hsqrt_lt : Real.sqrt 2 < (141422 : ℝ) / 100000 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have h1 : (4225 : ℝ) / 10000 * Real.log 2 < 1 - Real.sqrt 2 / 2 := by linarith
    have hmul : (1 / Real.log 2) * (1 - Real.sqrt 2 / 2) = (1 - Real.sqrt 2 / 2) / Real.log 2 := by ring
    rw [hmul, lt_div_iff₀ hlog_pos]
    exact h1
  · linarith

lemma c8_purity_ineq_of_rational
    (P1sum P2sum : ℝ) (hP1 : 0 ≤ P1sum) (hP2 : 0 ≤ P2sum)
    (h_rat : (19950 : ℝ) ≤ 4225 * P1sum + 9940 * P2sum) :
    (1995 : ℝ) / 1000 ≤
      (1 / Real.log 2) * (1 - Real.sqrt 2 / 2) * P1sum +
      (12 / 5 : ℝ) * (Real.sqrt 2 - 1) * P2sum := by
  have hw := c8_purity_weight_bounds
  have h1 : (4225 : ℝ) / 10000 * P1sum ≤ (1 / Real.log 2) * (1 - Real.sqrt 2 / 2) * P1sum :=
    mul_le_mul_of_nonneg_right hw.1.le hP1
  have h2 : (9940 : ℝ) / 10000 * P2sum ≤ (12 / 5 : ℝ) * (Real.sqrt 2 - 1) * P2sum :=
    mul_le_mul_of_nonneg_right hw.2.le hP2
  linarith

lemma c8_neg_log_ge_cubic (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 - x) + (1 - x) ^ 2 / 2 + (1 - x) ^ 3 / 3 ≤ -Real.log x := by
  let f : ℝ → ℝ := fun y => -Real.log y - (1 - y) - (1 - y) ^ 2 / 2 - (1 - y) ^ 3 / 3
  have hderiv : ∀ y : ℝ, 0 < y → HasDerivAt f (-(1 - y) ^ 3 / y) y := by
    intro y hy
    have hlog : HasDerivAt (fun t : ℝ => -Real.log t) (-y⁻¹) y :=
      (Real.hasDerivAt_log hy.ne').neg
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) y :=
      (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2 / 2)
        (((2 : ℕ) : ℝ) * (1 - y) ^ (2 - 1) * (0 - 1) / 2) y :=
      (h1.pow 2).div_const 2
    have h3 : HasDerivAt (fun t : ℝ => (1 - t) ^ 3 / 3)
        (((3 : ℕ) : ℝ) * (1 - y) ^ (3 - 1) * (0 - 1) / 3) y :=
      (h1.pow 3).div_const 3
    convert ((hlog.sub h1).sub h2).sub h3 using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hy.ne']
    ring
  have hanti : AntitoneOn f (Set.Ioc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
    · intro y hy
      exact (hderiv y hy.1).continuousAt.continuousWithinAt
    · intro y hy
      exact (hderiv y (interior_subset hy).1).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : y ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hy
      rw [(hderiv y hy'.1).deriv, neg_div]
      have hnum : (0 : ℝ) ≤ (1 - y) ^ 3 / y :=
        div_nonneg (pow_nonneg (by linarith [hy'.2]) 3) hy'.1.le
      linarith
  have hle : f 1 ≤ f x := hanti ⟨hx0, hx1⟩ (Set.right_mem_Ioc.mpr zero_lt_one) hx1
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1] at hle
  dsimp only [f] at hle
  linarith

lemma c8_square_crofton_weights_lower :
    (29289 : ℝ) / 100000 < 1 - Real.sqrt 2 / 2 ∧
    (41421 : ℝ) / 100000 < Real.sqrt 2 - 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor
  · have hlt : Real.sqrt 2 < (141422 : ℝ) / 100000 := by nlinarith
    linarith
  · have hgt : (141421 : ℝ) / 100000 < Real.sqrt 2 := by nlinarith
    linarith

lemma c8_square_crofton_gt_444_of_lower
    (S1 S2 : ℝ) (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2)
    (h_rat : (444000 : ℝ) < 29289 * S1 + 41421 * S2) :
    (444 : ℝ) / 100 < (1 - Real.sqrt 2 / 2) * S1 + (Real.sqrt 2 - 1) * S2 := by
  have hw := c8_square_crofton_weights_lower
  have h1 : (29289 : ℝ) / 100000 * S1 ≤ (1 - Real.sqrt 2 / 2) * S1 :=
    mul_le_mul_of_nonneg_right hw.1.le hS1
  have h2 : (41421 : ℝ) / 100000 * S2 ≤ (Real.sqrt 2 - 1) * S2 :=
    mul_le_mul_of_nonneg_right hw.2.le hS2
  linarith

lemma c8_neg_log_ge_cubic_pos (x : ℝ) (hx0 : 0 < x) :
    (1 - x) + (1 - x) ^ 2 / 2 + (1 - x) ^ 3 / 3 ≤ -Real.log x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact c8_neg_log_ge_cubic x hx0 hx1
  · let f : ℝ → ℝ := fun y => -Real.log y - (1 - y) - (1 - y) ^ 2 / 2 - (1 - y) ^ 3 / 3
    have hderiv : ∀ y : ℝ, 0 < y → HasDerivAt f (-(1 - y) ^ 3 / y) y := by
      intro y hy
      have hlog : HasDerivAt (fun t : ℝ => -Real.log t) (-y⁻¹) y :=
        (Real.hasDerivAt_log hy.ne').neg
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) y :=
        (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)
      have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2 / 2)
          (((2 : ℕ) : ℝ) * (1 - y) ^ (2 - 1) * (0 - 1) / 2) y :=
        (h1.pow 2).div_const 2
      have h3 : HasDerivAt (fun t : ℝ => (1 - t) ^ 3 / 3)
          (((3 : ℕ) : ℝ) * (1 - y) ^ (3 - 1) * (0 - 1) / 3) y :=
        (h1.pow 3).div_const 3
      convert ((hlog.sub h1).sub h2).sub h3 using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hy.ne']
      ring
    have hmono : MonotoneOn f (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · intro y hy
        have hy' : (1 : ℝ) ≤ y := Set.mem_Ici.mp hy
        exact (hderiv y (by linarith)).continuousAt.continuousWithinAt
      · intro y hy
        have hy' : (1 : ℝ) ≤ y := interior_subset hy
        exact (hderiv y (by linarith)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy' : (1 : ℝ) ≤ y := interior_subset hy
        rw [(hderiv y (by linarith)).deriv]
        have hnum : (0 : ℝ) ≤ -(1 - y) ^ 3 := by
          have hpow : (0 : ℝ) ≤ (y - 1) ^ 3 := pow_nonneg (by linarith) 3
          have heq : -(1 - y) ^ 3 = (y - 1) ^ 3 := by ring
          linarith
        exact div_nonneg hnum (by linarith)
    have hle : f 1 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx1.le) hx1.le
    have hf1 : f 1 = 0 := by simp [f]
    rw [hf1] at hle
    dsimp only [f] at hle
    linarith

lemma c8_neg_mul_log_ge_poly4_scaled (c x : ℝ) (hc : 0 < c) (hx0 : 0 ≤ x) :
    (-Real.log c + 11 / 6) * x - (3 / c) * x ^ 2 + (3 / (2 * c ^ 2)) * x ^ 3 -
      (1 / (3 * c ^ 3)) * x ^ 4 ≤ -(x * Real.log x) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · have ht : 0 < x / c := div_pos hx_pos hc
    have h := c8_neg_log_ge_cubic_pos (x / c) ht
    rw [Real.log_div hx_pos.ne' hc.ne'] at h
    have h' : -Real.log c + (1 - x / c) + (1 - x / c) ^ 2 / 2 + (1 - x / c) ^ 3 / 3 ≤
        -Real.log x := by linarith
    have hm := mul_le_mul_of_nonneg_left h' hx_pos.le
    rw [mul_neg] at hm
    have hc0 : c ≠ 0 := hc.ne'
    have hring :
        (-Real.log c + 11 / 6) * x - (3 / c) * x ^ 2 + (3 / (2 * c ^ 2)) * x ^ 3 -
          (1 / (3 * c ^ 3)) * x ^ 4 =
          x * (-Real.log c + (1 - x / c) + (1 - x / c) ^ 2 / 2 + (1 - x / c) ^ 3 / 3) := by
      field_simp [hc0]
      ring
    linarith

lemma c9_hermitian_sum_eigenvalues_pow_eq_trace {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (k : ℕ) :
    (∑ i : n, (hH.eigenvalues i) ^ k) = ((H ^ k).trace).re := by
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : n → ℂ)) ^ k =
      Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ k)) := by
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one]
    | succ m hm =>
      rw [pow_succ, hm, Matrix.diagonal_mul_diagonal]
      congr 1
  have hpow : H ^ k =
      ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ)) hH.eigenvectorUnitary)
        ((Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) ^ k) := by
    conv_lhs => rw [hH.spectral_theorem]
    exact (map_pow (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hH.eigenvectorUnitary) _ k).symm
  have htr : (H ^ k).trace = ∑ i : n, ((hH.eigenvalues i : ℂ) ^ k) := by
    rw [hpow, hdiag]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hH.eigenvectorUnitary.2.1,
        Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma c9_hermitian_block_entropy_ge_dyadic {n : Type*} [Fintype n] [DecidableEq n]
    (m : ℕ) (B : Matrix n n ℂ) (hB : B.IsHermitian)
    (h0 : ∀ i, 0 ≤ hB.eigenvalues i) :
    (m : ℝ) * (B.trace).re +
      ((11 / 6 : ℝ) * (B.trace).re -
        3 * (2 : ℝ) ^ m * ((B ^ 2).trace).re +
        (3 / 2 : ℝ) * (4 : ℝ) ^ m * ((B ^ 3).trace).re -
        (1 / 3 : ℝ) * (8 : ℝ) ^ m * ((B ^ 4).trace).re) / Real.log 2 ≤
    -∑ i, hB.eigenvalues i * Real.log (hB.eigenvalues i) / Real.log 2 := by
  set c : ℝ := ((2 : ℝ) ^ m)⁻¹
  have hc : 0 < c := by positivity
  have hlogc : -Real.log c = (m : ℝ) * Real.log 2 := by
    simp only [c, Real.log_inv, neg_neg, Real.log_pow]
  have hinv1 : 1 / c = (2 : ℝ) ^ m := by
    simp only [c, one_div, inv_inv]
  have hinv2 : 1 / c ^ 2 = (4 : ℝ) ^ m := by
    simp only [c, one_div, inv_pow, inv_inv]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hinv3 : 1 / c ^ 3 = (8 : ℝ) ^ m := by
    simp only [c, one_div, inv_pow, inv_inv]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hterm : ∀ i : n,
      ((m : ℝ) * Real.log 2 + 11 / 6) * hB.eigenvalues i -
        3 * (2 : ℝ) ^ m * (hB.eigenvalues i) ^ 2 +
        (3 / 2 : ℝ) * (4 : ℝ) ^ m * (hB.eigenvalues i) ^ 3 -
        (1 / 3 : ℝ) * (8 : ℝ) ^ m * (hB.eigenvalues i) ^ 4 ≤
      -(hB.eigenvalues i * Real.log (hB.eigenvalues i)) := by
    intro i
    have h := c8_neg_mul_log_ge_poly4_scaled c (hB.eigenvalues i) hc (h0 i)
    have h1 : 3 / c = 3 * (2 : ℝ) ^ m := by
      rw [div_eq_mul_one_div, hinv1]
    have h2 : 3 / (2 * c ^ 2) = (3 / 2 : ℝ) * (4 : ℝ) ^ m := by
      calc (3 : ℝ) / (2 * c ^ 2) = (3 / 2 : ℝ) * (1 / c ^ 2) := by ring
        _ = (3 / 2 : ℝ) * (4 : ℝ) ^ m := by rw [hinv2]
    have h3 : 1 / (3 * c ^ 3) = (1 / 3 : ℝ) * (8 : ℝ) ^ m := by
      calc (1 : ℝ) / (3 * c ^ 3) = (1 / 3 : ℝ) * (1 / c ^ 3) := by ring
        _ = (1 / 3 : ℝ) * (8 : ℝ) ^ m := by rw [hinv3]
    rw [hlogc, h1, h2, h3] at h
    exact h
  have hsum_le :
      ∑ i : n,
        (((m : ℝ) * Real.log 2 + 11 / 6) * hB.eigenvalues i -
          3 * (2 : ℝ) ^ m * (hB.eigenvalues i) ^ 2 +
          (3 / 2 : ℝ) * (4 : ℝ) ^ m * (hB.eigenvalues i) ^ 3 -
          (1 / 3 : ℝ) * (8 : ℝ) ^ m * (hB.eigenvalues i) ^ 4) ≤
      ∑ i : n, -(hB.eigenvalues i * Real.log (hB.eigenvalues i)) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (∑ i : n, hB.eigenvalues i) = (B.trace).re := by
    have h := c9_hermitian_sum_eigenvalues_pow_eq_trace B hB 1
    simpa only [pow_one] using h
  have h2 := c9_hermitian_sum_eigenvalues_pow_eq_trace B hB 2
  have h3 := c9_hermitian_sum_eigenvalues_pow_eq_trace B hB 3
  have h4 := c9_hermitian_sum_eigenvalues_pow_eq_trace B hB 4
  have hlhs :
      ∑ i : n,
        (((m : ℝ) * Real.log 2 + 11 / 6) * hB.eigenvalues i -
          3 * (2 : ℝ) ^ m * (hB.eigenvalues i) ^ 2 +
          (3 / 2 : ℝ) * (4 : ℝ) ^ m * (hB.eigenvalues i) ^ 3 -
          (1 / 3 : ℝ) * (8 : ℝ) ^ m * (hB.eigenvalues i) ^ 4) =
      ((m : ℝ) * Real.log 2 + 11 / 6) * (B.trace).re -
        3 * (2 : ℝ) ^ m * ((B ^ 2).trace).re +
        (3 / 2 : ℝ) * (4 : ℝ) ^ m * ((B ^ 3).trace).re -
        (1 / 3 : ℝ) * (8 : ℝ) ^ m * ((B ^ 4).trace).re := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2, h3, h4]
  rw [hlhs] at hsum_le
  have hdiv :
      (((m : ℝ) * Real.log 2 + 11 / 6) * (B.trace).re -
        3 * (2 : ℝ) ^ m * ((B ^ 2).trace).re +
        (3 / 2 : ℝ) * (4 : ℝ) ^ m * ((B ^ 3).trace).re -
        (1 / 3 : ℝ) * (8 : ℝ) ^ m * ((B ^ 4).trace).re) / Real.log 2 ≤
      (∑ i : n, -(hB.eigenvalues i * Real.log (hB.eigenvalues i))) / Real.log 2 :=
    div_le_div_of_nonneg_right hsum_le (le_of_lt hlog2_pos)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hlhs2 :
      (((m : ℝ) * Real.log 2 + 11 / 6) * (B.trace).re -
        3 * (2 : ℝ) ^ m * ((B ^ 2).trace).re +
        (3 / 2 : ℝ) * (4 : ℝ) ^ m * ((B ^ 3).trace).re -
        (1 / 3 : ℝ) * (8 : ℝ) ^ m * ((B ^ 4).trace).re) / Real.log 2 =
      (m : ℝ) * (B.trace).re +
        ((11 / 6 : ℝ) * (B.trace).re -
          3 * (2 : ℝ) ^ m * ((B ^ 2).trace).re +
          (3 / 2 : ℝ) * (4 : ℝ) ^ m * ((B ^ 3).trace).re -
          (1 / 3 : ℝ) * (8 : ℝ) ^ m * ((B ^ 4).trace).re) / Real.log 2 := by
    field_simp [hlog2_ne]
    ring
  have hrhs2 :
      (∑ i : n, -(hB.eigenvalues i * Real.log (hB.eigenvalues i))) / Real.log 2 =
      -∑ i : n, hB.eigenvalues i * Real.log (hB.eigenvalues i) / Real.log 2 := by
    rw [Finset.sum_neg_distrib, neg_div, Finset.sum_div]
  rw [hlhs2, hrhs2] at hdiv
  exact hdiv

lemma c9_sum_prod_sub_eq {α β : Type*} [Fintype α] [Fintype β]
    (a : α → ℝ) (b : β → ℝ)
    (hpow : ∀ k : ℕ, ∑ i : α, (a i) ^ k = ∑ j : β, (b j) ^ k)
    (T : Finset ℝ) :
    ∀ k : ℕ,
      ∑ i : α, (a i) ^ k * ∏ y ∈ T, (a i - y) =
      ∑ j : β, (b j) ^ k * ∏ y ∈ T, (b j - y) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, mul_one]
    exact hpow k
  | @insert c s hc ih =>
    intro k
    have hlhs : ∑ i : α, (a i) ^ k * ∏ y ∈ insert c s, (a i - y) =
        (∑ i : α, (a i) ^ (k + 1) * ∏ y ∈ s, (a i - y)) -
        c * (∑ i : α, (a i) ^ k * ∏ y ∈ s, (a i - y)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_insert hc, pow_succ]
      ring
    have hrhs : ∑ j : β, (b j) ^ k * ∏ y ∈ insert c s, (b j - y) =
        (∑ j : β, (b j) ^ (k + 1) * ∏ y ∈ s, (b j - y)) -
        c * (∑ j : β, (b j) ^ k * ∏ y ∈ s, (b j - y)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_insert hc, pow_succ]
      ring
    rw [hlhs, hrhs, ih (k + 1), ih k]

lemma c9_sum_fun_eq_of_sum_pow_eq {α β : Type*} [Fintype α] [Fintype β]
    (a : α → ℝ) (b : β → ℝ)
    (hpow : ∀ k : ℕ, ∑ i : α, (a i) ^ k = ∑ j : β, (b j) ^ k)
    (f : ℝ → ℝ) :
    ∑ i : α, f (a i) = ∑ j : β, f (b j) := by
  classical
  let S : Finset ℝ := Finset.image a Finset.univ ∪ Finset.image b Finset.univ
  have hcard : ∀ x : ℝ,
      ((Finset.univ.filter (fun i : α => a i = x)).card : ℝ) =
      ((Finset.univ.filter (fun j : β => b j = x)).card : ℝ) := by
    intro x
    let T : Finset ℝ := S.erase x
    have hpeq := c9_sum_prod_sub_eq a b hpow T 0
    simp only [pow_zero, one_mul] at hpeq
    have hsplit_a : ∑ i : α, ∏ y ∈ T, (a i - y) =
        ((Finset.univ.filter (fun i : α => a i = x)).card : ℝ) * ∏ y ∈ T, (x - y) := by
      have hsub : ∑ i ∈ Finset.univ.filter (fun i : α => a i = x), ∏ y ∈ T, (a i - y) =
          ∑ i : α, ∏ y ∈ T, (a i - y) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        have hne : a i ≠ x := fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        have hmem : a i ∈ T := Finset.mem_erase.mpr
          ⟨hne, Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩
        exact Finset.prod_eq_zero hmem (sub_self (a i))
      rw [← hsub]
      calc ∑ i ∈ Finset.univ.filter (fun i : α => a i = x), ∏ y ∈ T, (a i - y)
          = ∑ _i ∈ Finset.univ.filter (fun i : α => a i = x), ∏ y ∈ T, (x - y) :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = ((Finset.univ.filter (fun i : α => a i = x)).card : ℝ) * ∏ y ∈ T, (x - y) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsplit_b : ∑ j : β, ∏ y ∈ T, (b j - y) =
        ((Finset.univ.filter (fun j : β => b j = x)).card : ℝ) * ∏ y ∈ T, (x - y) := by
      have hsub : ∑ j ∈ Finset.univ.filter (fun j : β => b j = x), ∏ y ∈ T, (b j - y) =
          ∑ j : β, ∏ y ∈ T, (b j - y) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
        have hne : b j ≠ x := fun heq => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
        have hmem : b j ∈ T := Finset.mem_erase.mpr
          ⟨hne, Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ j))⟩
        exact Finset.prod_eq_zero hmem (sub_self (b j))
      rw [← hsub]
      calc ∑ j ∈ Finset.univ.filter (fun j : β => b j = x), ∏ y ∈ T, (b j - y)
          = ∑ _j ∈ Finset.univ.filter (fun j : β => b j = x), ∏ y ∈ T, (x - y) :=
            Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        _ = ((Finset.univ.filter (fun j : β => b j = x)).card : ℝ) * ∏ y ∈ T, (x - y) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hprod_ne : ∏ y ∈ T, (x - y) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro y hy
      exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hy).1)
    rw [hsplit_a, hsplit_b] at hpeq
    exact mul_right_cancel₀ hprod_ne hpeq
  have hfiber_a : ∑ i : α, f (a i) =
      ∑ x ∈ S, ((Finset.univ.filter (fun i : α => a i = x)).card : ℝ) * f x := by
    have hmaps : ∀ i ∈ (Finset.univ : Finset α), a i ∈ S := fun i _ =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
    rw [← Finset.sum_fiberwise_of_maps_to (g := a) hmaps (fun i => f (a i))]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ i ∈ Finset.univ.filter (fun i : α => a i = x), f (a i)
        = ∑ _i ∈ Finset.univ.filter (fun i : α => a i = x), f x :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = ((Finset.univ.filter (fun i : α => a i = x)).card : ℝ) * f x := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hfiber_b : ∑ j : β, f (b j) =
      ∑ x ∈ S, ((Finset.univ.filter (fun j : β => b j = x)).card : ℝ) * f x := by
    have hmaps : ∀ j ∈ (Finset.univ : Finset β), b j ∈ S := fun j _ =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ j))
    rw [← Finset.sum_fiberwise_of_maps_to (g := b) hmaps (fun j => f (b j))]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ j ∈ Finset.univ.filter (fun j : β => b j = x), f (b j)
        = ∑ _j ∈ Finset.univ.filter (fun j : β => b j = x), f x :=
          Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      _ = ((Finset.univ.filter (fun j : β => b j = x)).card : ℝ) * f x := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfiber_a, hfiber_b]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hcard x]

lemma c9_hermitian_entropy_eq_of_trace_pow_eq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (H₁ : Matrix m m ℂ) (hH₁ : H₁.IsHermitian)
    (H₂ : Matrix n n ℂ) (hH₂ : H₂.IsHermitian)
    (htr : ∀ k : ℕ, ((H₁ ^ k).trace).re = ((H₂ ^ k).trace).re) :
    -∑ i : m, hH₁.eigenvalues i * Real.log (hH₁.eigenvalues i) / Real.log 2 =
    -∑ j : n, hH₂.eigenvalues j * Real.log (hH₂.eigenvalues j) / Real.log 2 := by
  have hpow : ∀ k : ℕ, ∑ i : m, (hH₁.eigenvalues i) ^ k = ∑ j : n, (hH₂.eigenvalues j) ^ k := by
    intro k
    rw [c9_hermitian_sum_eigenvalues_pow_eq_trace H₁ hH₁ k,
        c9_hermitian_sum_eigenvalues_pow_eq_trace H₂ hH₂ k, htr k]
  congr 1
  exact c9_sum_fun_eq_of_sum_pow_eq hH₁.eigenvalues hH₂.eigenvalues hpow
    (fun x => x * Real.log x / Real.log 2)

lemma c9_hermitian_conj_unitary_isHermitian
    {n : Type*} [Fintype n]
    (H U : Matrix n n ℂ) (hH : H.IsHermitian) :
    (U.conjTranspose * H * U).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, ← Matrix.mul_assoc]

lemma c9_hermitian_entropy_conj_unitary
    {n : Type*} [Fintype n] [DecidableEq n]
    (H U : Matrix n n ℂ) (hH : H.IsHermitian)
    (hU1 : U.conjTranspose * U = 1) (hU2 : U * U.conjTranspose = 1) :
    -∑ i : n, (c9_hermitian_conj_unitary_isHermitian H U hH).eigenvalues i *
      Real.log ((c9_hermitian_conj_unitary_isHermitian H U hH).eigenvalues i) / Real.log 2 =
    -∑ i : n, hH.eigenvalues i * Real.log (hH.eigenvalues i) / Real.log 2 := by
  refine c9_hermitian_entropy_eq_of_trace_pow_eq (U.conjTranspose * H * U)
    (c9_hermitian_conj_unitary_isHermitian H U hH) H hH fun k => ?_
  have hpow : (U.conjTranspose * H * U) ^ k = U.conjTranspose * H ^ k * U := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mul_one, hU1]
    | succ m hm =>
      rw [pow_succ, pow_succ, hm]
      calc U.conjTranspose * H ^ m * U * (U.conjTranspose * H * U)
          = U.conjTranspose * H ^ m * (U * U.conjTranspose) * H * U := by
            simp only [Matrix.mul_assoc]
        _ = U.conjTranspose * H ^ m * 1 * H * U := by rw [hU2]
        _ = U.conjTranspose * (H ^ m * H) * U := by
            rw [Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hpow]
  have htr : (U.conjTranspose * H ^ k * U).trace = (H ^ k).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  rw [htr]

lemma c9_hermitian_fromBlocks_isHermitian
    {m n : Type*} (B₁ : Matrix m m ℂ) (B₂ : Matrix n n ℂ)
    (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian) :
    (Matrix.fromBlocks B₁ 0 0 B₂).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_zero, hB₁.eq, hB₂.eq]

lemma c9_hermitian_entropy_fromBlocks
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B₁ : Matrix m m ℂ) (B₂ : Matrix n n ℂ)
    (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian) :
    -∑ x : m ⊕ n, (c9_hermitian_fromBlocks_isHermitian B₁ B₂ hB₁ hB₂).eigenvalues x *
      Real.log ((c9_hermitian_fromBlocks_isHermitian B₁ B₂ hB₁ hB₂).eigenvalues x) / Real.log 2 =
    (-∑ i : m, hB₁.eigenvalues i * Real.log (hB₁.eigenvalues i) / Real.log 2) +
    (-∑ j : n, hB₂.eigenvalues j * Real.log (hB₂.eigenvalues j) / Real.log 2) := by
  have hpow_mat : ∀ k : ℕ,
      (Matrix.fromBlocks B₁ 0 0 B₂) ^ k = Matrix.fromBlocks (B₁ ^ k) 0 0 (B₂ ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.fromBlocks_one]
    | succ r hr =>
      rw [pow_succ, pow_succ, pow_succ, hr, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hpow_eig : ∀ k : ℕ,
      ∑ x : m ⊕ n, ((c9_hermitian_fromBlocks_isHermitian B₁ B₂ hB₁ hB₂).eigenvalues x) ^ k =
      ∑ x : m ⊕ n, (Sum.elim hB₁.eigenvalues hB₂.eigenvalues x) ^ k := by
    intro k
    rw [c9_hermitian_sum_eigenvalues_pow_eq_trace _
          (c9_hermitian_fromBlocks_isHermitian B₁ B₂ hB₁ hB₂) k, hpow_mat k]
    have htr : (Matrix.fromBlocks (B₁ ^ k) 0 0 (B₂ ^ k)).trace =
        (B₁ ^ k).trace + (B₂ ^ k).trace := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
    rw [htr, Complex.add_re,
        ← c9_hermitian_sum_eigenvalues_pow_eq_trace B₁ hB₁ k,
        ← c9_hermitian_sum_eigenvalues_pow_eq_trace B₂ hB₂ k]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hsum := c9_sum_fun_eq_of_sum_pow_eq
    (c9_hermitian_fromBlocks_isHermitian B₁ B₂ hB₁ hB₂).eigenvalues
    (Sum.elim hB₁.eigenvalues hB₂.eigenvalues) hpow_eig
    (fun x => x * Real.log x / Real.log 2)
  rw [hsum]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_add]

lemma c9_hermitian_diagonal_isHermitian
    {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
  · have h' : i ≠ j := Ne.symm h
    simp only [h, h', ↓reduceIte, star_zero]

lemma c9_hermitian_entropy_diagonal
    {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    -∑ i : n, (c9_hermitian_diagonal_isHermitian d).eigenvalues i *
      Real.log ((c9_hermitian_diagonal_isHermitian d).eigenvalues i) / Real.log 2 =
    -∑ i : n, d i * Real.log (d i) / Real.log 2 := by
  have hpow : ∀ k : ℕ,
      (Matrix.diagonal (fun i : n => (d i : ℂ))) ^ k =
        Matrix.diagonal (fun i : n => ((d i : ℂ) ^ k)) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one]
    | succ m hm =>
      rw [pow_succ, hm, Matrix.diagonal_mul_diagonal]
      congr 1
  have hpow_eig : ∀ k : ℕ,
      ∑ i : n, ((c9_hermitian_diagonal_isHermitian d).eigenvalues i) ^ k = ∑ i : n, (d i) ^ k := by
    intro k
    rw [c9_hermitian_sum_eigenvalues_pow_eq_trace _ (c9_hermitian_diagonal_isHermitian d) k,
        hpow k, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  congr 1
  exact c9_sum_fun_eq_of_sum_pow_eq (c9_hermitian_diagonal_isHermitian d).eigenvalues d hpow_eig
    (fun x => x * Real.log x / Real.log 2)

lemma c9_hermitian_reindex_isHermitian
    {m n : Type*} (e : m ≃ n) (H : Matrix m m ℂ) (hH : H.IsHermitian) :
    (Matrix.reindex e e H).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hij := congrFun (congrFun hH.eq (e.symm i)) (e.symm j)
  simpa only [Matrix.conjTranspose_apply] using hij

lemma c9_hermitian_entropy_reindex
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (H : Matrix m m ℂ) (hH : H.IsHermitian) :
    -∑ i : n, (c9_hermitian_reindex_isHermitian e H hH).eigenvalues i *
      Real.log ((c9_hermitian_reindex_isHermitian e H hH).eigenvalues i) / Real.log 2 =
    -∑ j : m, hH.eigenvalues j * Real.log (hH.eigenvalues j) / Real.log 2 := by
  refine c9_hermitian_entropy_eq_of_trace_pow_eq (Matrix.reindex e e H)
    (c9_hermitian_reindex_isHermitian e H hH) H hH fun k => ?_
  have hpow : (Matrix.reindex e e H) ^ k = Matrix.reindex e e (H ^ k) := by
    induction k with
    | zero =>
      ext i j
      simp only [pow_zero, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.one_apply, e.symm.injective.eq_iff]
    | succ r hr =>
      rw [pow_succ, pow_succ, hr]
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm (fun x => (H ^ r) (e.symm i) x * H x (e.symm j))
  rw [hpow]
  have htr : (Matrix.reindex e e (H ^ k)).trace = (H ^ k).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun x => (H ^ k) x x)
  rw [htr]

def c9_sym2 (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if i = 0 then (if j = 0 then (a : ℂ) else (b : ℂ))
    else (if j = 0 then (b : ℂ) else (c : ℂ))

lemma c9_sym2_isHermitian (a b c : ℝ) : (c9_sym2 a b c).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [c9_sym2, Complex.star_def]

lemma c9_sym2_trace (a b c : ℝ) : ((c9_sym2 a b c).trace).re = a + c := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  simp [c9_sym2, Complex.add_re, Complex.ofReal_re]

lemma c9_sym2_sq (a b c : ℝ) :
    (c9_sym2 a b c) ^ 2 = c9_sym2 (a ^ 2 + b ^ 2) (b * (a + c)) (b ^ 2 + c ^ 2) := by
  rw [sq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [c9_sym2] <;> push_cast <;> ring

lemma c10_sym2_mul_trace (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ((c9_sym2 a₁ b₁ c₁ * c9_sym2 a₂ b₂ c₂).trace).re =
      a₁ * a₂ + 2 * b₁ * b₂ + c₁ * c₂ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    c9_sym2, ite_true, h10, ite_false,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma c10_sym2_trace_pow (a b c : ℝ) :
    ((c9_sym2 a b c).trace).re = a + c ∧
    (((c9_sym2 a b c) ^ 2).trace).re = a ^ 2 + 2 * b ^ 2 + c ^ 2 ∧
    (((c9_sym2 a b c) ^ 3).trace).re =
      (a ^ 2 + b ^ 2) * a + 2 * (b * (a + c)) * b + (b ^ 2 + c ^ 2) * c ∧
    (((c9_sym2 a b c) ^ 4).trace).re =
      (a ^ 2 + b ^ 2) ^ 2 + 2 * (b * (a + c)) ^ 2 + (b ^ 2 + c ^ 2) ^ 2 := by
  refine ⟨c9_sym2_trace a b c, ?_, ?_, ?_⟩
  · rw [sq, c10_sym2_mul_trace]; ring
  · rw [pow_succ, c9_sym2_sq, c10_sym2_mul_trace]
  · have h4 : (c9_sym2 a b c) ^ 4 = (c9_sym2 a b c) ^ 2 * (c9_sym2 a b c) ^ 2 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    rw [h4, c9_sym2_sq, c10_sym2_mul_trace]; ring

lemma c10_hermitian_entropy_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    -∑ i : n, hA.eigenvalues i * Real.log (hA.eigenvalues i) / Real.log 2 =
    -∑ i : n, hB.eigenvalues i * Real.log (hB.eigenvalues i) / Real.log 2 := by
  subst h
  rfl

lemma c10_hermitian_trace_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (A.trace).re = ∑ i : n, hA.eigenvalues i := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hU : star U * U = 1 := by
    simp [U]
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have htr : A.trace = ∑ i : n, (hA.eigenvalues i : ℂ) := by
    calc A.trace
        = (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U).trace :=
          congrArg Matrix.trace hspec
      _ = (star U * U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).trace := by
          rw [hU, Matrix.one_mul]
      _ = ∑ i : n, (hA.eigenvalues i : ℂ) := by
          simp [Matrix.trace_diagonal]
  rw [htr]
  simp

lemma c10_hermitian_sq_trace_eq_sum_eigenvalues_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ((A ^ 2).trace).re = ∑ i : n, (hA.eigenvalues i) ^ 2 := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hU : star U * U = 1 := by
    simp [U]
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hsq : A ^ 2 = U * (D * D) * star U := by
    rw [sq, hspec]
    calc (U * D * star U) * (U * D * star U)
        = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have htr : (A ^ 2).trace = ∑ i : n, ((hA.eigenvalues i : ℂ) ^ 2) := by
    calc (A ^ 2).trace
        = (U * (D * D) * star U).trace := by rw [hsq]
      _ = (star U * U * (D * D)).trace := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = (D * D).trace := by rw [hU, Matrix.one_mul]
      _ = ∑ i : n, ((hA.eigenvalues i : ℂ) ^ 2) := by
          simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
  rw [htr]
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]

lemma c10_div_log2_ge_of_nonneg (x : ℝ) (hx : 0 ≤ x) :
    x / ((6932 : ℝ) / 10000) ≤ x / Real.log 2 := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 2 < (6932 : ℝ) / 10000 :=
    lt_trans Real.log_two_lt_d9 (by norm_num)
  exact div_le_div_of_nonneg_left hx hlog_pos hlog_lt.le

lemma c10_div_log2_ge_of_nonpos (x : ℝ) (hx : x ≤ 0) :
    x / ((6931 : ℝ) / 10000) ≤ x / Real.log 2 := by
  have hlog_gt : (6931 : ℝ) / 10000 < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hpos : (0 : ℝ) < (6931 : ℝ) / 10000 := by norm_num
  have h1 : (-x) / Real.log 2 ≤ (-x) / ((6931 : ℝ) / 10000) :=
    div_le_div_of_nonneg_left (neg_nonneg.mpr hx) hpos hlog_gt.le
  rw [neg_div, neg_div] at h1
  linarith

lemma c10_neg_mul_log2_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 3) :
    -(a * Real.log a / Real.log 2) ≤ -(b * Real.log b / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices h : -(a * Real.log a) ≤ -(b * Real.log b) by
    have hdiv := div_le_div_of_nonneg_right h hlog2.le
    rw [neg_div, neg_div] at hdiv
    exact hdiv
  have hcont : ContinuousOn (fun t : ℝ => -(t * Real.log t)) (Set.Icc a b) :=
    Real.continuous_mul_log.neg.continuousOn
  have hderiv : ∀ x ∈ interior (Set.Icc a b),
      HasDerivAt (fun t : ℝ => -(t * Real.log t)) (-(Real.log x + 1)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := lt_of_le_of_lt ha hx.1
    have h1 : HasDerivAt (fun t : ℝ => -(t * Real.log t))
        (-(1 * Real.log x + x * x⁻¹)) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_log hxpos.ne')).neg
    have h2 : -(1 * Real.log x + x * x⁻¹) = -(Real.log x + 1) := by
      rw [one_mul, mul_inv_cancel₀ hxpos.ne']
    rwa [h2] at h1
  have hdiff : DifferentiableOn ℝ (fun t : ℝ => -(t * Real.log t)) (interior (Set.Icc a b)) :=
    fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Icc a b),
      0 ≤ deriv (fun t : ℝ => -(t * Real.log t)) x := by
    intro x hx
    rw [(hderiv x hx).deriv]
    rw [interior_Icc] at hx
    have hxpos : 0 < x := lt_of_le_of_lt ha hx.1
    have hxlt : x < 1 / 3 := lt_of_lt_of_le hx.2 hb
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact hexp
    have hlogx : Real.log x ≤ Real.log (1 / 3) :=
      Real.log_le_log hxpos hxlt.le
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlogx
    linarith
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff hnonneg
    ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab

lemma c10_diag1_isHermitian (x : ℝ) :
    (Matrix.diagonal (fun _ : Fin 1 => (x : ℂ))).IsHermitian := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.conjTranspose]

lemma c10_diag1_eigenvalue (x : ℝ) :
    (c10_diag1_isHermitian x).eigenvalues 0 = x := by
  have h := c10_hermitian_trace_eq_sum_eigenvalues _ (c10_diag1_isHermitian x)
  simp only [Fin.sum_univ_one, Matrix.trace_diagonal, Complex.ofReal_re] at h
  exact h.symm

lemma c10_neg_mul_log2_ge_dyadic (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (m : ℝ) * x +
      ((11 / 6 : ℝ) * x - 3 * (2 : ℝ) ^ m * x ^ 2 +
        (3 / 2 : ℝ) * (4 : ℝ) ^ m * x ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ m * x ^ 4) /
        Real.log 2 ≤
      -(x * Real.log x / Real.log 2) := by
  have h0 : ∀ i : Fin 1, 0 ≤ (c10_diag1_isHermitian x).eigenvalues i := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi, c10_diag1_eigenvalue]
    exact hx
  have h := c9_hermitian_block_entropy_ge_dyadic m
    (Matrix.diagonal (fun _ : Fin 1 => (x : ℂ))) (c10_diag1_isHermitian x) h0
  have hpow : ∀ k : ℕ,
      (((Matrix.diagonal (fun _ : Fin 1 => (x : ℂ))) ^ k).trace).re = x ^ k := by
    intro k
    have hDk : (Matrix.diagonal (fun _ : Fin 1 => (x : ℂ))) ^ k =
        Matrix.diagonal (fun _ : Fin 1 => ((x : ℂ) ^ k)) := by
      induction k with
      | zero => ext i j; fin_cases i; fin_cases j; simp
      | succ k ih =>
          rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
          ext i j; fin_cases i; fin_cases j; simp [pow_succ]
    rw [hDk, Matrix.trace_diagonal, Fin.sum_univ_one, ← Complex.ofReal_pow, Complex.ofReal_re]
  have ht1 : ((Matrix.diagonal (fun _ : Fin 1 => (x : ℂ))).trace).re = x := by
    simp [Matrix.trace_diagonal]
  rw [ht1, hpow 2, hpow 3, hpow 4, Fin.sum_univ_one, c10_diag1_eigenvalue] at h
  exact h

lemma c10_sym2_entropy_ge_of_eigs (a b c l₁ l₂ : ℝ)
    (h0 : ∀ i, 0 ≤ (c9_sym2_isHermitian a b c).eigenvalues i)
    (hl1 : 0 ≤ l₁) (hl2 : 0 ≤ l₂)
    (hbracket : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y →
      x + y = a + c → x ^ 2 + y ^ 2 = a ^ 2 + 2 * b ^ 2 + c ^ 2 →
      l₁ ≤ x ∧ x ≤ 1 / 3 ∧ l₂ ≤ y ∧ y ≤ 1 / 3) :
    -(l₁ * Real.log l₁ / Real.log 2) + -(l₂ * Real.log l₂ / Real.log 2) ≤
      -∑ i : Fin 2, (c9_sym2_isHermitian a b c).eigenvalues i *
        Real.log ((c9_sym2_isHermitian a b c).eigenvalues i) / Real.log 2 := by
  let hH := c9_sym2_isHermitian a b c
  let e0 := hH.eigenvalues 0
  let e1 := hH.eigenvalues 1
  have hsum : e0 + e1 = a + c := by
    have ht := c10_hermitian_trace_eq_sum_eigenvalues (c9_sym2 a b c) hH
    rw [c9_sym2_trace, Fin.sum_univ_two] at ht
    exact ht.symm
  have hsq : e0 ^ 2 + e1 ^ 2 = a ^ 2 + 2 * b ^ 2 + c ^ 2 := by
    have ht := c10_hermitian_sq_trace_eq_sum_eigenvalues_sq (c9_sym2 a b c) hH
    obtain ⟨_, ht2, _, _⟩ := c10_sym2_trace_pow a b c
    rw [ht2, Fin.sum_univ_two] at ht
    exact ht.symm
  have hgoal : -(e0 * Real.log e0 / Real.log 2) + -(e1 * Real.log e1 / Real.log 2) =
      -∑ i : Fin 2, hH.eigenvalues i * Real.log (hH.eigenvalues i) / Real.log 2 := by
    rw [Fin.sum_univ_two]; ring
  rw [← hgoal]
  rcases le_total e0 e1 with hle | hle
  · obtain ⟨h1, h2, h3, h4⟩ := hbracket e0 e1 (h0 0) (h0 1) hle hsum hsq
    exact add_le_add (c10_neg_mul_log2_mono hl1 h1 h2) (c10_neg_mul_log2_mono hl2 h3 h4)
  · obtain ⟨h1, h2, h3, h4⟩ := hbracket e1 e0 (h0 1) (h0 0) hle
      (by linarith) (by linarith)
    linarith [c10_neg_mul_log2_mono hl1 h1 h2, c10_neg_mul_log2_mono hl2 h3 h4]

def c10_fin4Equiv : Fin 4 ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) where
  toFun
    | ⟨0, _⟩ => Sum.inl (Sum.inl 0)
    | ⟨1, _⟩ => Sum.inl (Sum.inr 0)
    | ⟨2, _⟩ => Sum.inr (Sum.inl 0)
    | ⟨3, _⟩ => Sum.inr (Sum.inr 0)
  invFun
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr _) => 1
    | Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr _) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with (i | i) | (i | i) <;> fin_cases i <;> rfl

lemma c10_diag4_isHermitian (d : Fin 4 → ℝ) :
    (Matrix.diagonal (fun i : Fin 4 => (d i : ℂ))).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]

lemma c10_diag4_entropy (d : Fin 4 → ℝ) :
    -∑ i : Fin 4, (c10_diag4_isHermitian d).eigenvalues i *
      Real.log ((c10_diag4_isHermitian d).eigenvalues i) / Real.log 2 =
    -(d 0 * Real.log (d 0) / Real.log 2) + -(d 1 * Real.log (d 1) / Real.log 2) +
    -(d 2 * Real.log (d 2) / Real.log 2) + -(d 3 * Real.log (d 3) / Real.log 2) := by
  let D := Matrix.diagonal (fun i : Fin 4 => (d i : ℂ))
  let D0 := Matrix.diagonal (fun _ : Fin 1 => (d 0 : ℂ))
  let D1 := Matrix.diagonal (fun _ : Fin 1 => (d 1 : ℂ))
  let D2 := Matrix.diagonal (fun _ : Fin 1 => (d 2 : ℂ))
  let D3 := Matrix.diagonal (fun _ : Fin 1 => (d 3 : ℂ))
  let B01 := Matrix.fromBlocks D0 0 0 D1
  let B23 := Matrix.fromBlocks D2 0 0 D3
  let Ball := Matrix.fromBlocks B01 0 0 B23
  let h01 := c9_hermitian_fromBlocks_isHermitian D0 D1
    (c10_diag1_isHermitian (d 0)) (c10_diag1_isHermitian (d 1))
  let h23 := c9_hermitian_fromBlocks_isHermitian D2 D3
    (c10_diag1_isHermitian (d 2)) (c10_diag1_isHermitian (d 3))
  let hall := c9_hermitian_fromBlocks_isHermitian B01 B23 h01 h23
  have hEq : Matrix.reindex c10_fin4Equiv c10_fin4Equiv D = Ball := by
    ext x y
    rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp [D, D0, D1, D2, D3, B01, B23, Ball, c10_fin4Equiv, Matrix.reindex_apply,
        Matrix.submatrix_apply]
  have he01 :
      -∑ x, h01.eigenvalues x * Real.log (h01.eigenvalues x) / Real.log 2 =
        -(d 0 * Real.log (d 0) / Real.log 2) + -(d 1 * Real.log (d 1) / Real.log 2) := by
    rw [c9_hermitian_entropy_fromBlocks D0 D1
      (c10_diag1_isHermitian (d 0)) (c10_diag1_isHermitian (d 1))]
    simp only [Fin.sum_univ_one, c10_diag1_eigenvalue]
  have he23 :
      -∑ x, h23.eigenvalues x * Real.log (h23.eigenvalues x) / Real.log 2 =
        -(d 2 * Real.log (d 2) / Real.log 2) + -(d 3 * Real.log (d 3) / Real.log 2) := by
    rw [c9_hermitian_entropy_fromBlocks D2 D3
      (c10_diag1_isHermitian (d 2)) (c10_diag1_isHermitian (d 3))]
    simp only [Fin.sum_univ_one, c10_diag1_eigenvalue]
  calc -∑ i : Fin 4, (c10_diag4_isHermitian d).eigenvalues i *
          Real.log ((c10_diag4_isHermitian d).eigenvalues i) / Real.log 2
      = -∑ x, (c9_hermitian_reindex_isHermitian c10_fin4Equiv D
          (c10_diag4_isHermitian d)).eigenvalues x *
          Real.log ((c9_hermitian_reindex_isHermitian c10_fin4Equiv D
          (c10_diag4_isHermitian d)).eigenvalues x) / Real.log 2 :=
        (c9_hermitian_entropy_reindex c10_fin4Equiv D (c10_diag4_isHermitian d)).symm
    _ = -∑ x, hall.eigenvalues x * Real.log (hall.eigenvalues x) / Real.log 2 :=
        c10_hermitian_entropy_congr _ hall hEq
    _ = (-∑ x, h01.eigenvalues x * Real.log (h01.eigenvalues x) / Real.log 2) +
        (-∑ x, h23.eigenvalues x * Real.log (h23.eigenvalues x) / Real.log 2) :=
        c9_hermitian_entropy_fromBlocks B01 B23 h01 h23
    _ = ((-(d 0 * Real.log (d 0) / Real.log 2)) + (-(d 1 * Real.log (d 1) / Real.log 2))) +
        ((-(d 2 * Real.log (d 2) / Real.log 2)) + (-(d 3 * Real.log (d 3) / Real.log 2))) := by
        rw [he01, he23]
    _ = _ := by ring

lemma c10_lb_88_267 :
    (52677 : ℝ) / 100000 ≤ -((88 / 267 : ℝ) * Real.log (88 / 267) / Real.log 2) := by
  have h1 := c10_neg_mul_log2_ge_dyadic 2 (88 / 267) (by norm_num)
  have h2 := c10_div_log2_ge_of_nonpos
    ((11 / 6 : ℝ) * (88 / 267) - 3 * (2 : ℝ) ^ 2 * (88 / 267) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 2 * (88 / 267) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 2 * (88 / 267) ^ 4)
    (by norm_num)
  linarith [show (52677 : ℝ) / 100000 ≤ (2 : ℝ) * (88 / 267) +
    ((11 / 6 : ℝ) * (88 / 267) - 3 * (2 : ℝ) ^ 2 * (88 / 267) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 2 * (88 / 267) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 2 * (88 / 267) ^ 4) /
      ((6931 : ℝ) / 10000) by norm_num]

lemma c10_lb_91_534 :
    (43420 : ℝ) / 100000 ≤ -((91 / 534 : ℝ) * Real.log (91 / 534) / Real.log 2) := by
  have h1 := c10_neg_mul_log2_ge_dyadic 3 (91 / 534) (by norm_num)
  have h2 := c10_div_log2_ge_of_nonpos
    ((11 / 6 : ℝ) * (91 / 534) - 3 * (2 : ℝ) ^ 3 * (91 / 534) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 3 * (91 / 534) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 3 * (91 / 534) ^ 4)
    (by norm_num)
  linarith [show (43420 : ℝ) / 100000 ≤ (3 : ℝ) * (91 / 534) +
    ((11 / 6 : ℝ) * (91 / 534) - 3 * (2 : ℝ) ^ 3 * (91 / 534) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 3 * (91 / 534) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 3 * (91 / 534) ^ 4) /
      ((6931 : ℝ) / 10000) by norm_num]

lemma c10_lb_36_89 :
    (52795 : ℝ) / 100000 ≤ -((36 / 89 : ℝ) * Real.log (36 / 89) / Real.log 2) := by
  have h1 := c10_neg_mul_log2_ge_dyadic 1 (36 / 89) (by norm_num)
  have h2 := c10_div_log2_ge_of_nonneg
    ((11 / 6 : ℝ) * (36 / 89) - 3 * (2 : ℝ) ^ 1 * (36 / 89) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 1 * (36 / 89) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 1 * (36 / 89) ^ 4)
    (by norm_num)
  linarith [show (52795 : ℝ) / 100000 ≤ (1 : ℝ) * (36 / 89) +
    ((11 / 6 : ℝ) * (36 / 89) - 3 * (2 : ℝ) ^ 1 * (36 / 89) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 1 * (36 / 89) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 1 * (36 / 89) ^ 4) /
      ((6932 : ℝ) / 10000) by norm_num]

lemma c10_lb_4_89 :
    (20102 : ℝ) / 100000 ≤ -((4 / 89 : ℝ) * Real.log (4 / 89) / Real.log 2) := by
  have h1 := c10_neg_mul_log2_ge_dyadic 4 (4 / 89) (by norm_num)
  have h2 := c10_div_log2_ge_of_nonneg
    ((11 / 6 : ℝ) * (4 / 89) - 3 * (2 : ℝ) ^ 4 * (4 / 89) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 4 * (4 / 89) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 4 * (4 / 89) ^ 4)
    (by norm_num)
  linarith [show (20102 : ℝ) / 100000 ≤ (4 : ℝ) * (4 / 89) +
    ((11 / 6 : ℝ) * (4 / 89) - 3 * (2 : ℝ) ^ 4 * (4 / 89) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 4 * (4 / 89) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 4 * (4 / 89) ^ 4) /
      ((6932 : ℝ) / 10000) by norm_num]

lemma c10_lb_4_801 :
    (3817 : ℝ) / 100000 ≤ -((4 / 801 : ℝ) * Real.log (4 / 801) / Real.log 2) := by
  have h1 := c10_neg_mul_log2_ge_dyadic 8 (4 / 801) (by norm_num)
  have h2 := c10_div_log2_ge_of_nonpos
    ((11 / 6 : ℝ) * (4 / 801) - 3 * (2 : ℝ) ^ 8 * (4 / 801) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 8 * (4 / 801) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 8 * (4 / 801) ^ 4)
    (by norm_num)
  linarith [show (3817 : ℝ) / 100000 ≤ (8 : ℝ) * (4 / 801) +
    ((11 / 6 : ℝ) * (4 / 801) - 3 * (2 : ℝ) ^ 8 * (4 / 801) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 8 * (4 / 801) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 8 * (4 / 801) ^ 4) /
      ((6931 : ℝ) / 10000) by norm_num]

lemma c10_lb_21_178 :
    (36377 : ℝ) / 100000 ≤ -((21 / 178 : ℝ) * Real.log (21 / 178) / Real.log 2) := by
  have h1 := c10_neg_mul_log2_ge_dyadic 3 (21 / 178) (by norm_num)
  have h2 := c10_div_log2_ge_of_nonneg
    ((11 / 6 : ℝ) * (21 / 178) - 3 * (2 : ℝ) ^ 3 * (21 / 178) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 3 * (21 / 178) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 3 * (21 / 178) ^ 4)
    (by norm_num)
  linarith [show (36377 : ℝ) / 100000 ≤ (3 : ℝ) * (21 / 178) +
    ((11 / 6 : ℝ) * (21 / 178) - 3 * (2 : ℝ) ^ 3 * (21 / 178) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 3 * (21 / 178) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 3 * (21 / 178) ^ 4) /
      ((6932 : ℝ) / 10000) by norm_num]

lemma c10_lb_1_534 :
    (1696 : ℝ) / 100000 ≤ -((1 / 534 : ℝ) * Real.log (1 / 534) / Real.log 2) := by
  have h1 := c10_neg_mul_log2_ge_dyadic 9 (1 / 534) (by norm_num)
  have h2 := c10_div_log2_ge_of_nonneg
    ((11 / 6 : ℝ) * (1 / 534) - 3 * (2 : ℝ) ^ 9 * (1 / 534) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 9 * (1 / 534) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 9 * (1 / 534) ^ 4)
    (by norm_num)
  linarith [show (1696 : ℝ) / 100000 ≤ (9 : ℝ) * (1 / 534) +
    ((11 / 6 : ℝ) * (1 / 534) - 3 * (2 : ℝ) ^ 9 * (1 / 534) ^ 2 +
      (3 / 2 : ℝ) * (4 : ℝ) ^ 9 * (1 / 534) ^ 3 - (1 / 3 : ℝ) * (8 : ℝ) ^ 9 * (1 / 534) ^ 4) /
      ((6932 : ℝ) / 10000) by norm_num]

noncomputable def c10_B2 : Matrix (Fin 2) (Fin 2) ℂ := c9_sym2 (80 / 801) (34 / 801) (65 / 3204)

lemma c10_B2_isHermitian : c10_B2.IsHermitian :=
  c9_sym2_isHermitian (80 / 801) (34 / 801) (65 / 3204)

lemma c10_B2_eigs_nonneg (i : Fin 2) : 0 ≤ c10_B2_isHermitian.eigenvalues i := by
  let e0 := c10_B2_isHermitian.eigenvalues 0
  let e1 := c10_B2_isHermitian.eigenvalues 1
  have hsum : e0 + e1 = 80 / 801 + 65 / 3204 := by
    have ht := c10_hermitian_trace_eq_sum_eigenvalues c10_B2 c10_B2_isHermitian
    dsimp only [c10_B2] at ht
    rw [c9_sym2_trace, Fin.sum_univ_two] at ht
    exact ht.symm
  have hsq : e0 ^ 2 + e1 ^ 2 = (80 / 801) ^ 2 + 2 * (34 / 801) ^ 2 + (65 / 3204) ^ 2 := by
    have ht := c10_hermitian_sq_trace_eq_sum_eigenvalues_sq c10_B2 c10_B2_isHermitian
    obtain ⟨_, ht2, _, _⟩ := c10_sym2_trace_pow (80 / 801) (34 / 801) (65 / 3204)
    dsimp only [c10_B2] at ht
    rw [ht2, Fin.sum_univ_two] at ht
    exact ht.symm
  have hprod : 0 < e0 * e1 := by
    have h2 : 2 * (e0 * e1) = (e0 + e1) ^ 2 - (e0 ^ 2 + e1 ^ 2) := by ring
    rw [hsum, hsq] at h2
    linarith
  have he0 : 0 ≤ e0 := by
    by_contra h
    have hlt : e0 < 0 := lt_of_not_ge h
    have h1 : 0 < e1 := by linarith
    have hneg : e0 * e1 < 0 := mul_neg_of_neg_of_pos hlt h1
    linarith
  have he1 : 0 ≤ e1 := by
    by_contra h
    have hlt : e1 < 0 := lt_of_not_ge h
    have h0 : 0 < e0 := by linarith
    have hneg : e0 * e1 < 0 := mul_neg_of_pos_of_neg h0 hlt
    linarith
  fin_cases i
  · exact he0
  · exact he1

lemma c10_B2_entropy_ge :
    (38073 : ℝ) / 100000 ≤
      -∑ i : Fin 2, c10_B2_isHermitian.eigenvalues i *
        Real.log (c10_B2_isHermitian.eigenvalues i) / Real.log 2 := by
  have h := c10_sym2_entropy_ge_of_eigs (80 / 801) (34 / 801) (65 / 3204) (1 / 534) (21 / 178)
    c10_B2_eigs_nonneg (by norm_num) (by norm_num) (by
      intro x y _hx _hy hxy hsum hsq
      have hdiff_nonneg : 0 ≤ y - x := sub_nonneg.mpr hxy
      have hdiff_sq : (y - x) ^ 2 = 2 * (x ^ 2 + y ^ 2) - (x + y) ^ 2 := by ring
      rw [hsum, hsq] at hdiff_sq
      have hlo : (372 / 3204 : ℝ) ≤ y - x := by nlinarith
      have hhi : y - x ≤ (373 / 3204 : ℝ) := by nlinarith
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩)
  have h12 : (38073 : ℝ) / 100000 ≤
      -((1 / 534 : ℝ) * Real.log (1 / 534) / Real.log 2) +
      -((21 / 178 : ℝ) * Real.log (21 / 178) / Real.log 2) := by
    linarith [c10_lb_1_534, c10_lb_21_178]
  exact le_trans h12 h

noncomputable def c10_H4_r : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2;
     (1 / 2 : ℝ), -1 / 2, 1 / 2, -1 / 2;
     (1 / 2 : ℝ), 1 / 2, -1 / 2, -1 / 2;
     (1 / 2 : ℝ), -1 / 2, -1 / 2, 1 / 2]

noncomputable def c10_H4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (fun i j => (c10_H4_r i j : ℂ))

noncomputable def c10_B4_diag : Fin 4 → ℝ := ![36 / 89, 4 / 89, 4 / 89, 4 / 801]

noncomputable def c10_B4_r : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(100 / 801 : ℝ), 80 / 801, 80 / 801, 64 / 801;
     (80 / 801 : ℝ), 100 / 801, 64 / 801, 80 / 801;
     (80 / 801 : ℝ), 64 / 801, 100 / 801, 80 / 801;
     (64 / 801 : ℝ), 80 / 801, 80 / 801, 100 / 801]

noncomputable def c10_B4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (fun i j => (c10_B4_r i j : ℂ))

lemma c10_H4_conjTranspose : c10_H4.conjTranspose = c10_H4 := by
  ext i j
  simp only [Matrix.conjTranspose_apply, c10_H4, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [c10_H4_r]

lemma c10_H4_unitary :
    c10_H4.conjTranspose * c10_H4 = 1 ∧ c10_H4 * c10_H4.conjTranspose = 1 := by
  have h1 : c10_H4 * c10_H4 = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, c10_H4, Matrix.of_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
    fin_cases i <;> fin_cases j <;> simp [c10_H4_r] <;> norm_num
  rw [c10_H4_conjTranspose]
  exact ⟨h1, h1⟩

lemma c10_B4_isHermitian : c10_B4.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, c10_B4, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [c10_B4_r]

lemma c10_B4_eq_mul :
    c10_H4 * Matrix.diagonal (fun i : Fin 4 => (c10_B4_diag i : ℂ)) * c10_H4 = c10_B4 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, c10_H4, c10_B4, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [c10_H4_r, c10_B4_diag, c10_B4_r] <;> norm_num

lemma c10_B4_entropy_ge :
    (96816 : ℝ) / 100000 ≤
      -∑ i : Fin 4, c10_B4_isHermitian.eigenvalues i *
        Real.log (c10_B4_isHermitian.eigenvalues i) / Real.log 2 := by
  let D := Matrix.diagonal (fun i : Fin 4 => (c10_B4_diag i : ℂ))
  have htot :
      -∑ i : Fin 4, c10_B4_isHermitian.eigenvalues i *
        Real.log (c10_B4_isHermitian.eigenvalues i) / Real.log 2 =
      -(c10_B4_diag 0 * Real.log (c10_B4_diag 0) / Real.log 2) +
      -(c10_B4_diag 1 * Real.log (c10_B4_diag 1) / Real.log 2) +
      -(c10_B4_diag 2 * Real.log (c10_B4_diag 2) / Real.log 2) +
      -(c10_B4_diag 3 * Real.log (c10_B4_diag 3) / Real.log 2) := by
    calc -∑ i : Fin 4, c10_B4_isHermitian.eigenvalues i *
            Real.log (c10_B4_isHermitian.eigenvalues i) / Real.log 2
        = -∑ i : Fin 4, (c9_hermitian_conj_unitary_isHermitian D c10_H4
            (c10_diag4_isHermitian c10_B4_diag)).eigenvalues i *
            Real.log ((c9_hermitian_conj_unitary_isHermitian D c10_H4
            (c10_diag4_isHermitian c10_B4_diag)).eigenvalues i) / Real.log 2 := by
          refine (c10_hermitian_entropy_congr
            (c9_hermitian_conj_unitary_isHermitian D c10_H4 (c10_diag4_isHermitian c10_B4_diag))
            c10_B4_isHermitian ?_).symm
          rw [c10_H4_conjTranspose]
          exact c10_B4_eq_mul
      _ = -∑ i : Fin 4, (c10_diag4_isHermitian c10_B4_diag).eigenvalues i *
            Real.log ((c10_diag4_isHermitian c10_B4_diag).eigenvalues i) / Real.log 2 :=
          c9_hermitian_entropy_conj_unitary D c10_H4 (c10_diag4_isHermitian c10_B4_diag)
            c10_H4_unitary.1 c10_H4_unitary.2
      _ = _ := c10_diag4_entropy c10_B4_diag
  rw [htot]
  have h0 : c10_B4_diag 0 = 36 / 89 := rfl
  have h1 : c10_B4_diag 1 = 4 / 89 := rfl
  have h2 : c10_B4_diag 2 = 4 / 89 := rfl
  have h3 : c10_B4_diag 3 = 4 / 801 := rfl
  rw [h0, h1, h2, h3]
  linarith [c10_lb_36_89, c10_lb_4_89, c10_lb_4_801]

noncomputable def c10_D1x1_diag : Fin 4 → ℝ := fun _ => 4 / 801

lemma c10_D1x1_entropy_ge :
    (15268 : ℝ) / 100000 ≤
      -∑ i : Fin 4, (c10_diag4_isHermitian c10_D1x1_diag).eigenvalues i *
        Real.log ((c10_diag4_isHermitian c10_D1x1_diag).eigenvalues i) / Real.log 2 := by
  rw [c10_diag4_entropy c10_D1x1_diag]
  simp only [c10_D1x1_diag]
  linarith [c10_lb_4_801]

noncomputable def c10_rho0_diag : Fin 4 → ℝ := ![88 / 267, 91 / 534, 91 / 534, 88 / 267]

lemma c10_rho0_entropy_ge :
    (192194 : ℝ) / 100000 ≤
      -∑ i : Fin 4, (c10_diag4_isHermitian c10_rho0_diag).eigenvalues i *
        Real.log ((c10_diag4_isHermitian c10_rho0_diag).eigenvalues i) / Real.log 2 := by
  rw [c10_diag4_entropy c10_rho0_diag]
  have h0 : c10_rho0_diag 0 = 88 / 267 := rfl
  have h1 : c10_rho0_diag 1 = 91 / 534 := rfl
  have h2 : c10_rho0_diag 2 = 91 / 534 := rfl
  have h3 : c10_rho0_diag 3 = 88 / 267 := rfl
  rw [h0, h1, h2, h3]
  linarith [c10_lb_88_267, c10_lb_91_534]

abbrev c10_BlockIdx := Fin 4 ⊕ (Fin 4 ⊕ ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)))

noncomputable def c10_B2_pair : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks c10_B2 0 0 c10_B2

noncomputable def c10_B2_quad :
    Matrix ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ℂ :=
  Matrix.fromBlocks c10_B2_pair 0 0 c10_B2_pair

noncomputable def c10_B01_rest : Matrix (Fin 4 ⊕ ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)))
    (Fin 4 ⊕ ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2))) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal (fun i : Fin 4 => (c10_D1x1_diag i : ℂ))) 0 0 c10_B2_quad

noncomputable def c10_B01_all : Matrix c10_BlockIdx c10_BlockIdx ℂ :=
  Matrix.fromBlocks c10_B4 0 0 c10_B01_rest

lemma c10_B2_pair_isHermitian : c10_B2_pair.IsHermitian :=
  c9_hermitian_fromBlocks_isHermitian c10_B2 c10_B2 c10_B2_isHermitian c10_B2_isHermitian

lemma c10_B2_quad_isHermitian : c10_B2_quad.IsHermitian :=
  c9_hermitian_fromBlocks_isHermitian c10_B2_pair c10_B2_pair
    c10_B2_pair_isHermitian c10_B2_pair_isHermitian

lemma c10_B01_rest_isHermitian : c10_B01_rest.IsHermitian :=
  c9_hermitian_fromBlocks_isHermitian _ c10_B2_quad
    (c10_diag4_isHermitian c10_D1x1_diag) c10_B2_quad_isHermitian

lemma c10_B01_all_isHermitian : c10_B01_all.IsHermitian :=
  c9_hermitian_fromBlocks_isHermitian c10_B4 c10_B01_rest
    c10_B4_isHermitian c10_B01_rest_isHermitian

lemma c10_B01_all_entropy_ge :
    (264376 : ℝ) / 100000 ≤
      -∑ i : c10_BlockIdx, c10_B01_all_isHermitian.eigenvalues i *
        Real.log (c10_B01_all_isHermitian.eigenvalues i) / Real.log 2 := by
  have h1 : -∑ i : c10_BlockIdx, c10_B01_all_isHermitian.eigenvalues i *
      Real.log (c10_B01_all_isHermitian.eigenvalues i) / Real.log 2 =
      (-∑ i : Fin 4, c10_B4_isHermitian.eigenvalues i *
        Real.log (c10_B4_isHermitian.eigenvalues i) / Real.log 2) +
      (-∑ j, c10_B01_rest_isHermitian.eigenvalues j *
        Real.log (c10_B01_rest_isHermitian.eigenvalues j) / Real.log 2) :=
    c9_hermitian_entropy_fromBlocks c10_B4 c10_B01_rest
      c10_B4_isHermitian c10_B01_rest_isHermitian
  have h2 : -∑ j, c10_B01_rest_isHermitian.eigenvalues j *
      Real.log (c10_B01_rest_isHermitian.eigenvalues j) / Real.log 2 =
      (-∑ i : Fin 4, (c10_diag4_isHermitian c10_D1x1_diag).eigenvalues i *
        Real.log ((c10_diag4_isHermitian c10_D1x1_diag).eigenvalues i) / Real.log 2) +
      (-∑ j, c10_B2_quad_isHermitian.eigenvalues j *
        Real.log (c10_B2_quad_isHermitian.eigenvalues j) / Real.log 2) :=
    c9_hermitian_entropy_fromBlocks
      (Matrix.diagonal (fun i : Fin 4 => (c10_D1x1_diag i : ℂ))) c10_B2_quad
      (c10_diag4_isHermitian c10_D1x1_diag) c10_B2_quad_isHermitian
  have h3 : -∑ j, c10_B2_quad_isHermitian.eigenvalues j *
      Real.log (c10_B2_quad_isHermitian.eigenvalues j) / Real.log 2 =
      (-∑ j, c10_B2_pair_isHermitian.eigenvalues j *
        Real.log (c10_B2_pair_isHermitian.eigenvalues j) / Real.log 2) +
      (-∑ j, c10_B2_pair_isHermitian.eigenvalues j *
        Real.log (c10_B2_pair_isHermitian.eigenvalues j) / Real.log 2) :=
    c9_hermitian_entropy_fromBlocks c10_B2_pair c10_B2_pair
      c10_B2_pair_isHermitian c10_B2_pair_isHermitian
  have h4 : -∑ j, c10_B2_pair_isHermitian.eigenvalues j *
      Real.log (c10_B2_pair_isHermitian.eigenvalues j) / Real.log 2 =
      (-∑ i : Fin 2, c10_B2_isHermitian.eigenvalues i *
        Real.log (c10_B2_isHermitian.eigenvalues i) / Real.log 2) +
      (-∑ i : Fin 2, c10_B2_isHermitian.eigenvalues i *
        Real.log (c10_B2_isHermitian.eigenvalues i) / Real.log 2) :=
    c9_hermitian_entropy_fromBlocks c10_B2 c10_B2
      c10_B2_isHermitian c10_B2_isHermitian
  rw [h1, h2, h3, h4]
  linarith [c10_B4_entropy_ge, c10_D1x1_entropy_ge, c10_B2_entropy_ge]

def c10_d_nat (s i : Fin 4) : ℕ :=
  if s.1 % 2 = 0 then (if i = 0 ∨ i = 3 then 2 else 1)
  else (if i = 0 ∨ i = 3 then 1 else 2)

def c10_bmix_nat (i j k l : Fin 2) : ℕ :=
  (if i = j ∧ k = l then 1 else 0) + (if j = k ∧ l = i then 1 else 0)

def c10_T_nat (a b c d : Fin 4) : ℕ :=
  c10_d_nat 0 a * c10_d_nat 1 b * c10_d_nat 2 c * c10_d_nat 3 d *
    c10_bmix_nat ⟨a.1 / 2, by omega⟩ ⟨b.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩ ⟨d.1 / 2, by omega⟩ *
    c10_bmix_nat ⟨a.1 % 2, by omega⟩ ⟨b.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩ ⟨d.1 % 2, by omega⟩

def c10_flip (i : Fin 4) : Fin 4 :=
  match i with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2

def c10_pairFromBlock : c10_BlockIdx → Fin 4 × Fin 4
  | Sum.inl ⟨0, _⟩ => (0, 0)
  | Sum.inl ⟨1, _⟩ => (1, 1)
  | Sum.inl ⟨2, _⟩ => (2, 2)
  | Sum.inl ⟨3, _⟩ => (3, 3)
  | Sum.inr (Sum.inl ⟨0, _⟩) => (0, 3)
  | Sum.inr (Sum.inl ⟨1, _⟩) => (1, 2)
  | Sum.inr (Sum.inl ⟨2, _⟩) => (2, 1)
  | Sum.inr (Sum.inl ⟨3, _⟩) => (3, 0)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl ⟨0, _⟩))) => (0, 1)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl ⟨1, _⟩))) => (2, 3)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr ⟨0, _⟩))) => (0, 2)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr ⟨1, _⟩))) => (1, 3)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨0, _⟩))) => (3, 2)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨1, _⟩))) => (1, 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨0, _⟩))) => (3, 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨1, _⟩))) => (2, 0)

def c10_blockFromPair : Fin 4 × Fin 4 → c10_BlockIdx
  | (⟨0, _⟩, ⟨0, _⟩) => Sum.inl 0
  | (⟨1, _⟩, ⟨1, _⟩) => Sum.inl 1
  | (⟨2, _⟩, ⟨2, _⟩) => Sum.inl 2
  | (⟨3, _⟩, ⟨3, _⟩) => Sum.inl 3
  | (⟨0, _⟩, ⟨3, _⟩) => Sum.inr (Sum.inl 0)
  | (⟨1, _⟩, ⟨2, _⟩) => Sum.inr (Sum.inl 1)
  | (⟨2, _⟩, ⟨1, _⟩) => Sum.inr (Sum.inl 2)
  | (⟨3, _⟩, ⟨0, _⟩) => Sum.inr (Sum.inl 3)
  | (⟨0, _⟩, ⟨1, _⟩) => Sum.inr (Sum.inr (Sum.inl (Sum.inl 0)))
  | (⟨2, _⟩, ⟨3, _⟩) => Sum.inr (Sum.inr (Sum.inl (Sum.inl 1)))
  | (⟨0, _⟩, ⟨2, _⟩) => Sum.inr (Sum.inr (Sum.inl (Sum.inr 0)))
  | (⟨1, _⟩, ⟨3, _⟩) => Sum.inr (Sum.inr (Sum.inl (Sum.inr 1)))
  | (⟨3, _⟩, ⟨2, _⟩) => Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))
  | (⟨1, _⟩, ⟨0, _⟩) => Sum.inr (Sum.inr (Sum.inr (Sum.inl 1)))
  | (⟨3, _⟩, ⟨1, _⟩) => Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))
  | (⟨2, _⟩, ⟨0, _⟩) => Sum.inr (Sum.inr (Sum.inr (Sum.inr 1)))

def c10_pairBlockEquiv : Fin 4 × Fin 4 ≃ c10_BlockIdx where
  toFun := c10_blockFromPair
  invFun := c10_pairFromBlock
  left_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv x := by
    rcases x with i | (i | ((i | i) | (i | i))) <;> fin_cases i <;> rfl

def c10_B4_num (i j : Fin 4) : ℕ :=
  if i = j then 400 else if i.1 + j.1 = 3 then 256 else 320

def c10_B2_num (i j : Fin 2) : ℕ :=
  if i = 0 ∧ j = 0 then 320 else if i = 1 ∧ j = 1 then 65 else 136

def c10_B01_num : c10_BlockIdx → c10_BlockIdx → ℕ
  | Sum.inl i, Sum.inl j => c10_B4_num i j
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => if i = j then 16 else 0
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl i))), Sum.inr (Sum.inr (Sum.inl (Sum.inl j))) =>
      c10_B2_num i j
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr i))), Sum.inr (Sum.inr (Sum.inl (Sum.inr j))) =>
      c10_B2_num i j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))), Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
      c10_B2_num i j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))), Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) =>
      c10_B2_num i j
  | _, _ => 0

lemma c10_B4_eq_num (i j : Fin 4) :
    c10_B4 i j = (c10_B4_num i j : ℂ) / 3204 := by
  simp only [c10_B4, Matrix.of_apply]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [c10_B4_r, c10_B4_num] <;> norm_num

lemma c10_B2_eq_num (i j : Fin 2) :
    c10_B2 i j = (c10_B2_num i j : ℂ) / 3204 := by
  fin_cases i <;> fin_cases j <;> simp [c10_B2, c9_sym2, c10_B2_num] <;> norm_num

lemma c10_D1x1_eq_num (i j : Fin 4) :
    Matrix.diagonal (fun k : Fin 4 => (c10_D1x1_diag k : ℂ)) i j =
      ((if i = j then (16 : ℕ) else 0 : ℕ) : ℂ) / 3204 := by
  fin_cases i <;> fin_cases j <;> simp [c10_D1x1_diag] <;> norm_num

lemma c10_B01_all_eq_num (x y : c10_BlockIdx) :
    c10_B01_all x y = (c10_B01_num x y : ℂ) / 3204 := by
  rcases x with i | (i | ((i | i) | (i | i))) <;>
    rcases y with j | (j | ((j | j) | (j | j))) <;>
    simp only [c10_B01_all, c10_B01_rest, c10_B2_quad, c10_B2_pair, c10_B01_num,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Nat.cast_zero, zero_div]
  · exact c10_B4_eq_num i j
  · exact c10_D1x1_eq_num i j
  · exact c10_B2_eq_num i j
  · exact c10_B2_eq_num i j
  · exact c10_B2_eq_num i j
  · exact c10_B2_eq_num i j

noncomputable def c10_filter : ∀ _s : Fin 4, Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ :=
  fun s => Matrix.diagonal (fun i => (c10_d_nat s i : ℂ))

noncomputable def c10_filter_inv : ∀ _s : Fin 4, Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ :=
  fun s => Matrix.diagonal (fun i => ((c10_d_nat s i : ℂ))⁻¹)

lemma c10_filter_invertible : localInvertible c10_filter := by
  intro s
  have hd_ne : ∀ i : Fin (2 * 2), (c10_d_nat s i : ℂ) ≠ 0 := by
    intro i
    have hnat : c10_d_nat s i ≠ 0 := by
      unfold c10_d_nat
      split_ifs <;> omega
    exact Nat.cast_ne_zero.mpr hnat
  have hmul : c10_filter s * c10_filter_inv s = 1 := by
    simp only [c10_filter, c10_filter_inv, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    exact mul_inv_cancel₀ (hd_ne i)
  have hmul' : c10_filter_inv s * c10_filter s = 1 := by
    simp only [c10_filter, c10_filter_inv, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    exact inv_mul_cancel₀ (hd_ne i)
  let u : (Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ)ˣ :=
    ⟨c10_filter s, c10_filter_inv s, hmul, hmul'⟩
  exact ⟨u, rfl⟩

lemma c10_filtered_tensor_eq (idx : Fin 4 → Fin (2 * 2)) :
    localFilterAct c10_filter (tensorProd Bmix Bmix) idx =
      (c10_T_nat (idx 0) (idx 1) (idx 2) (idx 3) : ℂ) := by
  have hact : localFilterAct c10_filter (tensorProd Bmix Bmix) idx =
      (∏ s : Fin 4, (c10_d_nat s (idx s) : ℂ)) * tensorProd Bmix Bmix idx := by
    simp only [localFilterAct, c10_filter]
    rw [Finset.sum_eq_single idx]
    · simp
    · intro j _ hne
      have ⟨s, hs⟩ : ∃ s, idx s ≠ j s := by
        by_contra h
        apply hne
        funext s
        by_contra hne_s
        exact h ⟨s, fun heq => hne_s heq.symm⟩
      have h0 : (∏ t : Fin 4,
          Matrix.diagonal (fun i : Fin (2 * 2) => (c10_d_nat t i : ℂ)) (idx t) (j t)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ idx) h
  rw [hact, Fin.prod_univ_four]
  simp only [tensorProd, Bmix, c10_T_nat, c10_bmix_nat]
  have h1 : ∀ x : Fin (2 * 2), (finProdFinEquiv.symm x).1 = ⟨x.1 / 2, by omega⟩ := by
    intro x; fin_cases x <;> decide
  have h2 : ∀ x : Fin (2 * 2), (finProdFinEquiv.symm x).2 = ⟨x.1 % 2, by omega⟩ := by
    intro x; fin_cases x <;> decide
  simp only [h1, h2]
  push_cast
  ring

lemma c10_filtered_ne_zero :
    localFilterAct c10_filter (tensorProd Bmix Bmix) ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ => 0)
  rw [c10_filtered_tensor_eq] at h0
  simp only [Pi.zero_apply, c10_T_nat, c10_d_nat, c10_bmix_nat] at h0
  norm_num at h0

lemma c10_score_gt_444 :
    (444 : ℝ) / 100 <
      (1 - Real.sqrt 2 / 2) * (4 * ((192194 : ℝ) / 100000)) +
      (Real.sqrt 2 - 1) * (2 * ((264376 : ℝ) / 100000)) :=
  c8_square_crofton_gt_444_of_lower _ _ (by norm_num) (by norm_num) (by norm_num)

lemma c10_neg_mul_log_le_one {x : ℝ} (hx : 0 ≤ x) : -(x * Real.log x) ≤ 1 := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · have h1 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    rw [Real.log_inv] at h1
    have h2 : x * (-Real.log x) ≤ x * (x⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left h1 hxpos.le
    rw [mul_sub, mul_inv_cancel₀ hxpos.ne', mul_one] at h2
    linarith

lemma c10_cutEntropy_le_card {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (L : Finset (Fin 4)) :
    cutEntropy T L ≤ (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ i : (s : L) → Fin (dim s.1),
      -((reducedDensityMatrix_isHermitian T L).eigenvalues i *
        Real.log ((reducedDensityMatrix_isHermitian T L).eigenvalues i) / Real.log 2) ≤
        1 / Real.log 2 := by
    intro i
    rw [← neg_div]
    exact div_le_div_of_nonneg_right
      (c10_neg_mul_log_le_one (c3_reducedDensityMatrix_eigenvalues_nonneg T L i)) hlog2.le
  have hmain :
      -∑ i : (s : L) → Fin (dim s.1),
          (reducedDensityMatrix_isHermitian T L).eigenvalues i *
          Real.log ((reducedDensityMatrix_isHermitian T L).eigenvalues i) / Real.log 2 ≤
        (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2 := by
    calc -∑ i : (s : L) → Fin (dim s.1),
            (reducedDensityMatrix_isHermitian T L).eigenvalues i *
            Real.log ((reducedDensityMatrix_isHermitian T L).eigenvalues i) / Real.log 2
        = ∑ i : (s : L) → Fin (dim s.1),
            -((reducedDensityMatrix_isHermitian T L).eigenvalues i *
              Real.log ((reducedDensityMatrix_isHermitian T L).eigenvalues i) / Real.log 2) := by
          rw [Finset.sum_neg_distrib]
      _ ≤ ∑ _i : (s : L) → Fin (dim s.1), (1 : ℝ) / Real.log 2 :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  unfold cutEntropy
  exact hmain

lemma c10_squareCroftonEntropy_le_bound {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    squareCroftonEntropy T ≤
      (1 - Real.sqrt 2 / 2) *
        ((Fintype.card ((s : ({0} : Finset (Fin 4))) → Fin (dim s.1)) : ℝ) / Real.log 2 +
         (Fintype.card ((s : ({1} : Finset (Fin 4))) → Fin (dim s.1)) : ℝ) / Real.log 2 +
         (Fintype.card ((s : ({2} : Finset (Fin 4))) → Fin (dim s.1)) : ℝ) / Real.log 2 +
         (Fintype.card ((s : ({3} : Finset (Fin 4))) → Fin (dim s.1)) : ℝ) / Real.log 2) +
      (Real.sqrt 2 - 1) *
        ((Fintype.card ((s : ({0, 1} : Finset (Fin 4))) → Fin (dim s.1)) : ℝ) / Real.log 2 +
         (Fintype.card ((s : ({1, 2} : Finset (Fin 4))) → Fin (dim s.1)) : ℝ) / Real.log 2) := by
  have hw := c8_square_crofton_weights_lower
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by linarith
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by linarith
  have hm0 := mul_le_mul_of_nonneg_left (c10_cutEntropy_le_card T {0}) hw1
  have hm1 := mul_le_mul_of_nonneg_left (c10_cutEntropy_le_card T {1}) hw1
  have hm2 := mul_le_mul_of_nonneg_left (c10_cutEntropy_le_card T {2}) hw1
  have hm3 := mul_le_mul_of_nonneg_left (c10_cutEntropy_le_card T {3}) hw1
  have hm01 := mul_le_mul_of_nonneg_left (c10_cutEntropy_le_card T {0, 1}) hw2
  have hm12 := mul_le_mul_of_nonneg_left (c10_cutEntropy_le_card T {1, 2}) hw2
  unfold squareCroftonEntropy
  simp only [mul_add]
  linarith

lemma c10_squareCroftonEntropy_le_price {dim : Fin 4 → ℕ}
    (T : Tensor 4 dim)
    (A : ∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hA : localInvertible A) (_hAT : localFilterAct A T ≠ 0) :
    squareCroftonEntropy (localFilterAct A T) ≤ squareCroftonSup T := by
  unfold squareCroftonSup
  refine le_csSup ?_ ⟨A, hA, rfl⟩
  refine ⟨(1 - Real.sqrt 2 / 2) *
      ((Fintype.card ((s : ({0} : Finset (Fin 4))) → Fin (dim s.1)) : ℝ) / Real.log 2 +
       (Fintype.card ((s : ({1} : Finset (Fin 4))) → Fin (dim s.1)) : ℝ) / Real.log 2 +
       (Fintype.card ((s : ({2} : Finset (Fin 4))) → Fin (dim s.1)) : ℝ) / Real.log 2 +
       (Fintype.card ((s : ({3} : Finset (Fin 4))) → Fin (dim s.1)) : ℝ) / Real.log 2) +
    (Real.sqrt 2 - 1) *
      ((Fintype.card ((s : ({0, 1} : Finset (Fin 4))) → Fin (dim s.1)) : ℝ) / Real.log 2 +
       (Fintype.card ((s : ({1, 2} : Finset (Fin 4))) → Fin (dim s.1)) : ℝ) / Real.log 2), ?_⟩
  rintro v ⟨B, _, hv⟩
  rw [hv]
  exact c10_squareCroftonEntropy_le_bound (localFilterAct B T)

lemma c10_bmix_two_copy_lower_of_cuts
    (h0 : (192194 : ℝ) / 100000 ≤
      cutEntropy (localFilterAct c10_filter (tensorProd Bmix Bmix)) {0})
    (h1 : (192194 : ℝ) / 100000 ≤
      cutEntropy (localFilterAct c10_filter (tensorProd Bmix Bmix)) {1})
    (h2 : (192194 : ℝ) / 100000 ≤
      cutEntropy (localFilterAct c10_filter (tensorProd Bmix Bmix)) {2})
    (h3 : (192194 : ℝ) / 100000 ≤
      cutEntropy (localFilterAct c10_filter (tensorProd Bmix Bmix)) {3})
    (h01 : (264376 : ℝ) / 100000 ≤
      cutEntropy (localFilterAct c10_filter (tensorProd Bmix Bmix)) {0, 1})
    (h12 : (264376 : ℝ) / 100000 ≤
      cutEntropy (localFilterAct c10_filter (tensorProd Bmix Bmix)) {1, 2}) :
    (444 : ℝ) / 100 < squareCroftonSup (tensorProd Bmix Bmix) := by
  have hw := c8_square_crofton_weights_lower
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by linarith
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by linarith
  have hscore : (444 : ℝ) / 100 <
      (1 - Real.sqrt 2 / 2) * ((192194 : ℝ) / 100000) +
      (1 - Real.sqrt 2 / 2) * ((192194 : ℝ) / 100000) +
      (1 - Real.sqrt 2 / 2) * ((192194 : ℝ) / 100000) +
      (1 - Real.sqrt 2 / 2) * ((192194 : ℝ) / 100000) +
      (Real.sqrt 2 - 1) * ((264376 : ℝ) / 100000) +
      (Real.sqrt 2 - 1) * ((264376 : ℝ) / 100000) := by
    have hs := c10_score_gt_444
    have heq :
        (1 - Real.sqrt 2 / 2) * (4 * ((192194 : ℝ) / 100000)) +
        (Real.sqrt 2 - 1) * (2 * ((264376 : ℝ) / 100000)) =
        (1 - Real.sqrt 2 / 2) * ((192194 : ℝ) / 100000) +
        (1 - Real.sqrt 2 / 2) * ((192194 : ℝ) / 100000) +
        (1 - Real.sqrt 2 / 2) * ((192194 : ℝ) / 100000) +
        (1 - Real.sqrt 2 / 2) * ((192194 : ℝ) / 100000) +
        (Real.sqrt 2 - 1) * ((264376 : ℝ) / 100000) +
        (Real.sqrt 2 - 1) * ((264376 : ℝ) / 100000) := by ring
    rwa [heq] at hs
  have hEnt : (444 : ℝ) / 100 <
      squareCroftonEntropy (localFilterAct c10_filter (tensorProd Bmix Bmix)) := by
    have hm0 := mul_le_mul_of_nonneg_left h0 hw1
    have hm1 := mul_le_mul_of_nonneg_left h1 hw1
    have hm2 := mul_le_mul_of_nonneg_left h2 hw1
    have hm3 := mul_le_mul_of_nonneg_left h3 hw1
    have hm01 := mul_le_mul_of_nonneg_left h01 hw2
    have hm12 := mul_le_mul_of_nonneg_left h12 hw2
    unfold squareCroftonEntropy
    simp only [mul_add]
    linarith
  exact lt_of_lt_of_le hEnt
    (c10_squareCroftonEntropy_le_price (tensorProd Bmix Bmix)
      c10_filter c10_filter_invertible c10_filtered_ne_zero)

noncomputable abbrev c10_T_prime : Tensor 4 (fun _ => 2 * 2) :=
  localFilterAct c10_filter (tensorProd Bmix Bmix)

lemma c10_flip_involutive (i : Fin 4) : c10_flip (c10_flip i) = i := by
  fin_cases i <;> rfl

lemma c10_nat_div_sqrt_mul_conj (x y : ℕ) :
    ((x : ℂ) / (Real.sqrt 3204 : ℂ)) * starRingEnd ℂ ((y : ℂ) / (Real.sqrt 3204 : ℂ)) =
      ((x * y : ℕ) : ℂ) / 3204 := by
  have hsq : (Real.sqrt 3204 : ℂ) * (Real.sqrt 3204 : ℂ) = 3204 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [map_div₀, Complex.conj_natCast, Complex.conj_ofReal, div_mul_div_comm, hsq, Nat.cast_mul]

lemma c10_nat_div_sqrt_mul_star (x y : ℕ) :
    ((x : ℂ) / (Real.sqrt 3204 : ℂ)) * star ((y : ℂ) / (Real.sqrt 3204 : ℂ)) =
      ((x * y : ℕ) : ℂ) / 3204 :=
  c10_nat_div_sqrt_mul_conj x y

def c11_rho0_val : Fin 4 → ℕ
  | ⟨0, _⟩ => 1056
  | ⟨1, _⟩ => 546
  | ⟨2, _⟩ => 546
  | ⟨3, _⟩ => 1056

def c11_equivIdx4 : (Fin 4 → Fin (2 * 2)) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 where
  toFun idx := (idx 0, idx 1, idx 2, idx 3)
  invFun t s := match s with
    | ⟨0, _⟩ => t.1
    | ⟨1, _⟩ => t.2.1
    | ⟨2, _⟩ => t.2.2.1
    | ⟨3, _⟩ => t.2.2.2
  left_inv idx := by
    funext s
    fin_cases s <;> rfl
  right_inv t := by
    rcases t with ⟨a, b, c, d⟩
    rfl

lemma c11_rho0_val_div (i : Fin 4) :
    ((c11_rho0_val i : ℕ) : ℂ) / 3204 = (c10_rho0_diag i : ℂ) := by
  fin_cases i <;> (dsimp only [c11_rho0_val, c10_rho0_diag]; norm_num)

def c11_equiv0 : Fin 4 ≃ ((s : ({0} : Finset (Fin 4))) → Fin (2 * 2)) where
  toFun i _ := i
  invFun a := a ⟨0, by decide⟩
  left_inv _ := rfl
  right_inv a := by
    funext s
    rcases s with ⟨v, hv⟩
    have hv0 : v = 0 := Finset.mem_singleton.mp hv
    subst hv0
    rfl

def c11_equiv0C :
    ({s : Fin 4 // s ∉ ({0} : Finset (Fin 4))} → Fin (2 * 2)) ≃ Fin 4 × Fin 4 × Fin 4 where
  toFun f := (f ⟨1, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩)
  invFun t s := if s.1 = 1 then t.1 else if s.1 = 2 then t.2.1 else t.2.2
  left_inv f := by
    funext s
    rcases s with ⟨v, hv⟩
    fin_cases v
    · exfalso; exact hv (by decide)
    · rfl
    · rfl
    · rfl
  right_inv t := by
    rcases t with ⟨b, c, d⟩
    rfl

def c11_equiv01C :
    ({s : Fin 4 // s ∉ ({0, 1} : Finset (Fin 4))} → Fin (2 * 2)) ≃ Fin 4 × Fin 4 where
  toFun f := (f ⟨2, by decide⟩, f ⟨3, by decide⟩)
  invFun t s := if s.1 = 2 then t.1 else t.2
  left_inv f := by
    funext s
    rcases s with ⟨v, hv⟩
    fin_cases v
    · exfalso; exact hv (by decide)
    · exfalso; exact hv (by decide)
    · rfl
    · rfl
  right_inv t := by
    rcases t with ⟨c, d⟩
    rfl

lemma c12_T_nat_norm_sq :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, c10_T_nat a b c d ^ 2 = 3204 := by
  simp only [Fin.sum_univ_four]; rfl

lemma c12_T_nat_rot_flip (a b c d : Fin 4) :
    c10_T_nat (c10_flip d) (c10_flip a) (c10_flip b) (c10_flip c) = c10_T_nat a b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

lemma c12_T_prime_normSq : tensorNormSq c10_T_prime = (3204 : ℝ) := by
  change ∑ idx : Fin 4 → Fin (2 * 2), ‖c10_T_prime idx‖ ^ 2 = (3204 : ℝ)
  have h1 : ∀ idx : Fin 4 → Fin (2 * 2),
      ‖c10_T_prime idx‖ ^ 2 = ((c10_T_nat (idx 0) (idx 1) (idx 2) (idx 3) ^ 2 : ℕ) : ℝ) := by
    intro idx; dsimp only [c10_T_prime]; rw [c10_filtered_tensor_eq idx]
    simp only [Complex.norm_natCast, Nat.cast_pow]
  simp_rw [h1]
  rw [Fintype.sum_equiv c11_equivIdx4
    (fun idx => ((c10_T_nat (idx 0) (idx 1) (idx 2) (idx 3) ^ 2 : ℕ) : ℝ))
    (fun p => ((c10_T_nat p.1 p.2.1 p.2.2.1 p.2.2.2 ^ 2 : ℕ) : ℝ)) (fun _ => rfl)]
  simp_rw [Fintype.sum_prod_type, ← Nat.cast_sum]
  rw [c12_T_nat_norm_sq]; norm_num

lemma c12_normalize_T_prime (idx : Fin 4 → Fin (2 * 2)) :
    normalizeTensor c10_T_prime idx =
      (c10_T_nat (idx 0) (idx 1) (idx 2) (idx 3) : ℂ) / (Real.sqrt 3204 : ℂ) := by
  change c10_T_prime idx / ((Real.sqrt (tensorNormSq c10_T_prime) : ℝ) : ℂ) = _
  rw [c12_T_prime_normSq]; dsimp only [c10_T_prime]; rw [c10_filtered_tensor_eq idx]

lemma c12_normalize_T_prime_rot_flip (f g : Fin 4 → Fin (2 * 2))
    (h : ∀ s : Fin 4, f s = c10_flip (g (s - 1))) :
    normalizeTensor c10_T_prime f = normalizeTensor c10_T_prime g := by
  rw [c12_normalize_T_prime f, c12_normalize_T_prime g, h 0, h 1, h 2, h 3]
  exact congrArg (fun n : ℕ => (n : ℂ) / (Real.sqrt 3204 : ℂ))
    (c12_T_nat_rot_flip (g 0) (g 1) (g 2) (g 3))

lemma c12_cutEntropy_rot_flip (L L' : Finset (Fin 4))
    (hL : ∀ s : Fin 4, s ∈ L ↔ (s - 1) ∈ L') :
    cutEntropy c10_T_prime L = cutEntropy c10_T_prime L' := by
  have hL_add : ∀ t : Fin 4, (t + 1) ∈ L ↔ t ∈ L' := fun t => by
    have h := hL (t + 1); rwa [add_sub_cancel_right] at h
  let eL : ((s : L) → Fin (2 * 2)) ≃ ((s : L') → Fin (2 * 2)) :=
    { toFun := fun i t => c10_flip (i ⟨t.1 + 1, (hL_add t.1).2 t.2⟩)
      invFun := fun j s => c10_flip (j ⟨s.1 - 1, (hL s.1).1 s.2⟩)
      left_inv := fun i => by
        funext ⟨s, hs⟩
        have hidx : (⟨s - 1 + 1, (hL_add (s - 1)).2 ((hL s).1 hs)⟩ : L) = ⟨s, hs⟩ :=
          Subtype.ext (sub_add_cancel s 1)
        dsimp only; rw [hidx, c10_flip_involutive]
      right_inv := fun j => by
        funext ⟨t, ht⟩
        have hidx : (⟨t + 1 - 1, (hL (t + 1)).1 ((hL_add t).2 ht)⟩ : L') = ⟨t, ht⟩ :=
          Subtype.ext (add_sub_cancel_right t 1)
        dsimp only; rw [hidx, c10_flip_involutive] }
  let eC : ({s : Fin 4 // s ∉ L} → Fin (2 * 2)) ≃ ({s : Fin 4 // s ∉ L'} → Fin (2 * 2)) :=
    { toFun := fun k t => c10_flip (k ⟨t.1 + 1, fun h => t.2 ((hL_add t.1).1 h)⟩)
      invFun := fun k' s => c10_flip (k' ⟨s.1 - 1, fun h => s.2 ((hL s.1).2 h)⟩)
      left_inv := fun k => by
        funext ⟨s, hs⟩
        have hidx : (⟨s - 1 + 1, fun h => (fun h' => hs ((hL s).2 h')) ((hL_add (s - 1)).1 h)⟩ :
            {x : Fin 4 // x ∉ L}) = ⟨s, hs⟩ := Subtype.ext (sub_add_cancel s 1)
        dsimp only; rw [hidx, c10_flip_involutive]
      right_inv := fun k' => by
        funext ⟨t, ht⟩
        have hidx : (⟨t + 1 - 1, fun h => (fun h' => ht ((hL_add t).1 h')) ((hL (t + 1)).2 h)⟩ :
            {x : Fin 4 // x ∉ L'}) = ⟨t, ht⟩ := Subtype.ext (add_sub_cancel_right t 1)
        dsimp only; rw [hidx, c10_flip_involutive] }
  have hmat : Matrix.reindex eL eL (reducedDensityMatrix c10_T_prime L) =
      reducedDensityMatrix c10_T_prime L' := by
    ext i' j'
    refine Fintype.sum_equiv eC _ _ (fun k => ?_)
    have hstep : ∀ (v : (s : L') → Fin (2 * 2)),
        normalizeTensor c10_T_prime (combineIdx L (eL.symm v) k) =
        normalizeTensor c10_T_prime (combineIdx L' v (eC k)) := by
      intro v; apply c12_normalize_T_prime_rot_flip; intro s
      change (if h : s ∈ L then eL.symm v ⟨s, h⟩ else k ⟨s, h⟩) =
        c10_flip (if h : s - 1 ∈ L' then v ⟨s - 1, h⟩ else eC k ⟨s - 1, h⟩)
      by_cases hs : s ∈ L
      · have hs' : s - 1 ∈ L' := (hL s).1 hs
        simp only [dite_eq_left, hs, hs']; rfl
      · have hs' : s - 1 ∉ L' := fun h => hs ((hL s).2 h)
        simp only [hs, hs']
        have hidx : (⟨s - 1 + 1, fun h => hs' ((hL_add (s - 1)).1 h)⟩ :
            {x : Fin 4 // x ∉ L}) = ⟨s, hs⟩ := Subtype.ext (sub_add_cancel s 1)
        change k ⟨s, hs⟩ = c10_flip (c10_flip (k ⟨s - 1 + 1, _⟩))
        rw [hidx, c10_flip_involutive]
    rw [hstep i', hstep j']
  rw [cutEntropy, cutEntropy,
    ← c9_hermitian_entropy_reindex eL _ (reducedDensityMatrix_isHermitian c10_T_prime L)]
  exact c10_hermitian_entropy_congr _ (reducedDensityMatrix_isHermitian c10_T_prime L') hmat

lemma c12_rho0_nat_eq (a a' : Fin 4) :
    ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      c10_T_nat a b c d * c10_T_nat a' b c d = if a = a' then c11_rho0_val a else 0 := by
  simp only [Fin.sum_univ_four]; fin_cases a <;> fin_cases a' <;> rfl

lemma c12_cut0_entropy_ge : (192194 : ℝ) / 100000 ≤ cutEntropy c10_T_prime {0} := by
  have hmat : Matrix.reindex c11_equiv0.symm c11_equiv0.symm
      (reducedDensityMatrix c10_T_prime {0}) =
      Matrix.diagonal (fun i : Fin 4 => (c10_rho0_diag i : ℂ)) := by
    ext a a'
    change ∑ k : {s : Fin 4 // s ∉ ({0} : Finset (Fin 4))} → Fin (2 * 2),
        normalizeTensor c10_T_prime
          (fun s => if h : s ∈ ({0} : Finset (Fin 4)) then c11_equiv0 a ⟨s, h⟩ else k ⟨s, h⟩) *
        star (normalizeTensor c10_T_prime
          (fun s => if h : s ∈ ({0} : Finset (Fin 4)) then c11_equiv0 a' ⟨s, h⟩ else k ⟨s, h⟩)) =
      Matrix.diagonal (fun i : Fin 4 => (c10_rho0_diag i : ℂ)) a a'
    have hidx : ∀ (u : Fin 4) (k : {s : Fin 4 // s ∉ ({0} : Finset (Fin 4))} → Fin (2 * 2)),
        normalizeTensor c10_T_prime
          (fun s => if h : s ∈ ({0} : Finset (Fin 4)) then c11_equiv0 u ⟨s, h⟩ else k ⟨s, h⟩) =
        (c10_T_nat u (c11_equiv0C k).1 (c11_equiv0C k).2.1 (c11_equiv0C k).2.2 : ℂ) /
          (Real.sqrt 3204 : ℂ) := by
      intro u k; rw [c12_normalize_T_prime]
      have h0 : (0 : Fin 4) ∈ ({0} : Finset (Fin 4)) := by decide
      have h1 : (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
      have h2 : (2 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
      have h3 : (3 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
      simp only [dite_eq_left, h0, h1, h2, h3]; rfl
    simp_rw [hidx, c10_nat_div_sqrt_mul_star]
    rw [Fintype.sum_equiv c11_equiv0C
      (fun k => ((c10_T_nat a (c11_equiv0C k).1 (c11_equiv0C k).2.1 (c11_equiv0C k).2.2 *
        c10_T_nat a' (c11_equiv0C k).1 (c11_equiv0C k).2.1 (c11_equiv0C k).2.2 : ℕ) : ℂ) / 3204)
      (fun p => ((c10_T_nat a p.1 p.2.1 p.2.2 * c10_T_nat a' p.1 p.2.1 p.2.2 : ℕ) : ℂ) / 3204)
      (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type, ← Finset.sum_div, ← Nat.cast_sum]
    rw [c12_rho0_nat_eq a a']
    by_cases ha : a = a'
    · subst ha; simp only [ite_true, Matrix.diagonal_apply_eq]; exact c11_rho0_val_div a
    · rw [Matrix.diagonal_apply_ne _ ha]; simp only [ha, ite_false, Nat.cast_zero, zero_div]
  rw [cutEntropy,
    ← c9_hermitian_entropy_reindex c11_equiv0.symm _ (reducedDensityMatrix_isHermitian c10_T_prime {0}),
    c10_hermitian_entropy_congr _ (c10_diag4_isHermitian c10_rho0_diag) hmat]
  exact c10_rho0_entropy_ge

lemma c12_pairBlock_symm (x : c10_BlockIdx) : c10_pairBlockEquiv.symm x = c10_pairFromBlock x := by
  rcases x with i | i | ((i | i) | (i | i)) <;> fin_cases i <;> rfl

def c12_equiv01Pair : (Fin 4 × Fin 4) ≃ ((s : ({0, 1} : Finset (Fin 4))) → Fin (2 * 2)) where
  toFun p s := if s.1 = 0 then p.1 else p.2
  invFun f := (f ⟨0, by decide⟩, f ⟨1, by decide⟩)
  left_inv p := by rcases p with ⟨a, b⟩; rfl
  right_inv f := by
    funext ⟨s, hs⟩
    fin_cases s
    · rfl
    · rfl
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)

def c12_equiv01 : c10_BlockIdx ≃ ((s : ({0, 1} : Finset (Fin 4))) → Fin (2 * 2)) :=
  c10_pairBlockEquiv.symm.trans c12_equiv01Pair

lemma c12_rho01_nat_inl (i : Fin 4) (y : c10_BlockIdx) :
    ∑ c : Fin 4, ∑ d : Fin 4,
      c10_T_nat (c10_pairFromBlock (Sum.inl i)).1 (c10_pairFromBlock (Sum.inl i)).2 c d *
      c10_T_nat (c10_pairFromBlock y).1 (c10_pairFromBlock y).2 c d = c10_B01_num (Sum.inl i) y := by
  simp only [Fin.sum_univ_four]
  rcases y with j | j | ((j | j) | (j | j)) <;> fin_cases i <;> fin_cases j <;> rfl

lemma c12_rho01_nat_mid (i : Fin 4) (y : c10_BlockIdx) :
    ∑ c : Fin 4, ∑ d : Fin 4,
      c10_T_nat (c10_pairFromBlock (Sum.inr (Sum.inl i))).1 (c10_pairFromBlock (Sum.inr (Sum.inl i))).2 c d *
      c10_T_nat (c10_pairFromBlock y).1 (c10_pairFromBlock y).2 c d =
      c10_B01_num (Sum.inr (Sum.inl i)) y := by
  simp only [Fin.sum_univ_four]
  rcases y with j | j | ((j | j) | (j | j)) <;> fin_cases i <;> fin_cases j <;> rfl

lemma c12_rho01_nat_r1 (x : Fin 2 ⊕ Fin 2) (y : c10_BlockIdx) :
    ∑ c : Fin 4, ∑ d : Fin 4,
      c10_T_nat (c10_pairFromBlock (Sum.inr (Sum.inr (Sum.inl x)))).1
                (c10_pairFromBlock (Sum.inr (Sum.inr (Sum.inl x)))).2 c d *
      c10_T_nat (c10_pairFromBlock y).1 (c10_pairFromBlock y).2 c d =
      c10_B01_num (Sum.inr (Sum.inr (Sum.inl x))) y := by
  simp only [Fin.sum_univ_four]
  rcases x with i | i <;> rcases y with j | j | ((j | j) | (j | j)) <;> fin_cases i <;> fin_cases j <;> rfl

lemma c12_rho01_nat_r2 (x : Fin 2 ⊕ Fin 2) (y : c10_BlockIdx) :
    ∑ c : Fin 4, ∑ d : Fin 4,
      c10_T_nat (c10_pairFromBlock (Sum.inr (Sum.inr (Sum.inr x)))).1
                (c10_pairFromBlock (Sum.inr (Sum.inr (Sum.inr x)))).2 c d *
      c10_T_nat (c10_pairFromBlock y).1 (c10_pairFromBlock y).2 c d =
      c10_B01_num (Sum.inr (Sum.inr (Sum.inr x))) y := by
  simp only [Fin.sum_univ_four]
  rcases x with i | i <;> rcases y with j | j | ((j | j) | (j | j)) <;> fin_cases i <;> fin_cases j <;> rfl

lemma c12_rho01_nat_eq (x y : c10_BlockIdx) :
    ∑ c : Fin 4, ∑ d : Fin 4,
      c10_T_nat (c10_pairFromBlock x).1 (c10_pairFromBlock x).2 c d *
      c10_T_nat (c10_pairFromBlock y).1 (c10_pairFromBlock y).2 c d = c10_B01_num x y := by
  rcases x with i | i | (x | x)
  · exact c12_rho01_nat_inl i y
  · exact c12_rho01_nat_mid i y
  · exact c12_rho01_nat_r1 x y
  · exact c12_rho01_nat_r2 x y

lemma c12_cut01_entropy_ge : (264376 : ℝ) / 100000 ≤ cutEntropy c10_T_prime {0, 1} := by
  have hmat : Matrix.reindex c12_equiv01.symm c12_equiv01.symm
      (reducedDensityMatrix c10_T_prime {0, 1}) = c10_B01_all := by
    ext x y
    change ∑ k : {s : Fin 4 // s ∉ ({0, 1} : Finset (Fin 4))} → Fin (2 * 2),
        normalizeTensor c10_T_prime
          (fun s => if h : s ∈ ({0, 1} : Finset (Fin 4)) then c12_equiv01 x ⟨s, h⟩ else k ⟨s, h⟩) *
        star (normalizeTensor c10_T_prime
          (fun s => if h : s ∈ ({0, 1} : Finset (Fin 4)) then c12_equiv01 y ⟨s, h⟩ else k ⟨s, h⟩)) =
      c10_B01_all x y
    have hidx : ∀ (u : c10_BlockIdx)
        (k : {s : Fin 4 // s ∉ ({0, 1} : Finset (Fin 4))} → Fin (2 * 2)),
        normalizeTensor c10_T_prime
          (fun s => if h : s ∈ ({0, 1} : Finset (Fin 4)) then c12_equiv01 u ⟨s, h⟩ else k ⟨s, h⟩) =
        (c10_T_nat (c10_pairFromBlock u).1 (c10_pairFromBlock u).2
          (c11_equiv01C k).1 (c11_equiv01C k).2 : ℂ) / (Real.sqrt 3204 : ℂ) := by
      intro u k; rw [c12_normalize_T_prime]
      have h0 : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
      have h1 : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
      have h2 : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
      have h3 : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
      simp only [dite_eq_left, h0, h1, h2, h3]
      change (c10_T_nat (c10_pairBlockEquiv.symm u).1 (c10_pairBlockEquiv.symm u).2
          (c11_equiv01C k).1 (c11_equiv01C k).2 : ℂ) / (Real.sqrt 3204 : ℂ) = _
      rw [c12_pairBlock_symm u]
    simp_rw [hidx, c10_nat_div_sqrt_mul_star]
    rw [Fintype.sum_equiv c11_equiv01C
      (fun k => ((c10_T_nat (c10_pairFromBlock x).1 (c10_pairFromBlock x).2
        (c11_equiv01C k).1 (c11_equiv01C k).2 *
        c10_T_nat (c10_pairFromBlock y).1 (c10_pairFromBlock y).2
        (c11_equiv01C k).1 (c11_equiv01C k).2 : ℕ) : ℂ) / 3204)
      (fun p => ((c10_T_nat (c10_pairFromBlock x).1 (c10_pairFromBlock x).2 p.1 p.2 *
        c10_T_nat (c10_pairFromBlock y).1 (c10_pairFromBlock y).2 p.1 p.2 : ℕ) : ℂ) / 3204)
      (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type, ← Finset.sum_div, ← Nat.cast_sum]
    rw [c12_rho01_nat_eq x y, ← c10_B01_all_eq_num x y]
  rw [cutEntropy,
    ← c9_hermitian_entropy_reindex c12_equiv01.symm _ (reducedDensityMatrix_isHermitian c10_T_prime {0, 1}),
    c10_hermitian_entropy_congr _ c10_B01_all_isHermitian hmat]
  exact c10_B01_all_entropy_ge

lemma c12_cut3_entropy_ge : (192194 : ℝ) / 100000 ≤ cutEntropy c10_T_prime {3} := by
  rw [← c12_cutEntropy_rot_flip {0} {3} (by decide)]; exact c12_cut0_entropy_ge

lemma c12_cut2_entropy_ge : (192194 : ℝ) / 100000 ≤ cutEntropy c10_T_prime {2} := by
  rw [← c12_cutEntropy_rot_flip {3} {2} (by decide)]; exact c12_cut3_entropy_ge

lemma c12_cut1_entropy_ge : (192194 : ℝ) / 100000 ≤ cutEntropy c10_T_prime {1} := by
  rw [← c12_cutEntropy_rot_flip {2} {1} (by decide)]; exact c12_cut2_entropy_ge

lemma c12_cut12_entropy_ge : (264376 : ℝ) / 100000 ≤ cutEntropy c10_T_prime {1, 2} := by
  rw [c12_cutEntropy_rot_flip {1, 2} {0, 1} (by decide)]; exact c12_cut01_entropy_ge

theorem qte_bmix_two_copy_lower :
    (444 : ℝ) / 100 < squareCroftonSup (tensorProd Bmix Bmix) :=
  c10_bmix_two_copy_lower_of_cuts c12_cut0_entropy_ge c12_cut1_entropy_ge
    c12_cut2_entropy_ge c12_cut3_entropy_ge c12_cut01_entropy_ge c12_cut12_entropy_ge

theorem c12_bmix_strict_superadd_of_single_222
    (h_single : squareCroftonSup Bmix ≤ (222 : ℝ) / 100) :
    squareCroftonSup Bmix + squareCroftonSup Bmix <
      squareCroftonSup (tensorProd Bmix Bmix) := by
  linarith [qte_bmix_two_copy_lower]

def c13_dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def c13_normSq3 (u : Fin 3 → ℝ) : ℝ :=
  c13_dot3 u u

lemma c13_normSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ c13_normSq3 u := by
  unfold c13_normSq3 c13_dot3
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

def c13_blochMat (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ((1 + u 2 : ℝ) : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => (u 0 : ℂ) - (u 1 : ℂ) * Complex.I
    | ⟨1, _⟩, ⟨0, _⟩ => (u 0 : ℂ) + (u 1 : ℂ) * Complex.I
    | ⟨1, _⟩, ⟨1, _⟩ => ((1 - u 2 : ℝ) : ℂ)

lemma c13_blochMat_det (u : Fin 3 → ℝ) :
    (c13_blochMat u).det = ((1 - c13_normSq3 u : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [c13_blochMat, Matrix.of_apply, c13_normSq3, c13_dot3]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im,
      Complex.add_im]
    ring
  · simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.mul_re,
      Complex.add_re]
    ring

def c13_D (u₁ u₂ u₃ : Fin 3 → ℝ) : ℝ :=
  8 * c13_dot3 u₁ u₂ + 8 * c13_dot3 u₂ u₃ + 4 * c13_dot3 u₁ u₃ + 12

lemma c13_D_eq_sum_sq (u₁ u₂ u₃ : Fin 3 → ℝ) :
    c13_D u₁ u₂ u₃ =
      2 * ((u₁ 0 + 2 * u₂ 0 + u₃ 0) ^ 2 + (u₁ 1 + 2 * u₂ 1 + u₃ 1) ^ 2 +
        (u₁ 2 + 2 * u₂ 2 + u₃ 2) ^ 2) +
      2 * (1 - c13_normSq3 u₁) + 8 * (1 - c13_normSq3 u₂) + 2 * (1 - c13_normSq3 u₃) := by
  unfold c13_D c13_normSq3 c13_dot3
  ring

lemma c13_bmix_price_le_of_invertible (B : ℝ)
    (h_inv : ∀ A : (s : Fin 4) → Matrix (Fin 2) (Fin 2) ℂ,
      localInvertible A →
      squareCroftonEntropy (localFilterAct A Bmix) ≤ B) :
    squareCroftonSup Bmix ≤ B := by
  unfold squareCroftonSup
  refine csSup_le ?_ ?_
  · refine ⟨squareCroftonEntropy (localFilterAct (fun _ => 1) Bmix),
      fun _ => 1, fun _ => isUnit_one, rfl⟩
  · rintro v ⟨A, hA, rfl⟩
    exact h_inv A hA

def c13_tuple4 (a b c d : Fin 2) : Fin 4 → Fin 2
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

def c13_fin4FunEquiv : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) where
  toFun := fun ⟨a, b, c, d⟩ => c13_tuple4 a b c d
  invFun := fun f => (f 0, f 1, f 2, f 3)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun f => by
    ext s
    fin_cases s <;> rfl

lemma c13_localFilterAct_bmix_eq (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (idx : Fin 4 → Fin 2) :
    localFilterAct A Bmix idx =
      (A 0 * (A 1).transpose) (idx 0) (idx 1) * (A 2 * (A 3).transpose) (idx 2) (idx 3) +
      (A 1 * (A 2).transpose) (idx 1) (idx 2) * (A 3 * (A 0).transpose) (idx 3) (idx 0) := by
  unfold localFilterAct Bmix
  rw [← Equiv.sum_comp c13_fin4FunEquiv]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [c13_fin4FunEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.prod_univ_four,
    c13_tuple4, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
    h01, h10, and_self, and_false, false_and, ↓reduceIte,
    add_zero, zero_add, mul_one, mul_zero]
  ring

lemma c13_bmix_filter_reduce_A0 (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hA : localInvertible A) :
    ∃ B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ,
      B 0 = 1 ∧ localInvertible B ∧
      localFilterAct B Bmix = localFilterAct A Bmix := by
  let u0 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := (hA 0).unit
  let g : Matrix (Fin 2) (Fin 2) ℂ := u0.inv
  let gi : Matrix (Fin 2) (Fin 2) ℂ := u0.val
  have hgi : gi = A 0 := (hA 0).unit_spec
  have hmul1 : gi * g = 1 := u0.val_inv
  have hmul2 : g * gi = 1 := u0.inv_val
  have hg_unit : IsUnit g := ⟨u0⁻¹, rfl⟩
  have hgiT_unit : IsUnit gi.transpose :=
    ⟨⟨gi.transpose, g.transpose,
      by rw [← Matrix.transpose_mul, hmul2, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, hmul1, Matrix.transpose_one]⟩, rfl⟩
  let G : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
    | ⟨0, _⟩ => g
    | ⟨1, _⟩ => gi.transpose
    | ⟨2, _⟩ => g
    | ⟨3, _⟩ => gi.transpose
  refine ⟨fun s => A s * G s, ?_, ?_, ?_⟩
  · change A 0 * g = 1
    rw [← hgi, hmul1]
  · intro s
    fin_cases s
    · exact (hA 0).mul hg_unit
    · exact (hA 1).mul hgiT_unit
    · exact (hA 2).mul hg_unit
    · exact (hA 3).mul hgiT_unit
  · funext idx
    rw [c13_localFilterAct_bmix_eq, c13_localFilterAct_bmix_eq]
    have h01 : (A 0 * G 0) * (A 1 * G 1).transpose = A 0 * (A 1).transpose := by
      change (A 0 * g) * (A 1 * gi.transpose).transpose = A 0 * (A 1).transpose
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc g gi, hmul2, Matrix.one_mul]
    have h23 : (A 2 * G 2) * (A 3 * G 3).transpose = A 2 * (A 3).transpose := by
      change (A 2 * g) * (A 3 * gi.transpose).transpose = A 2 * (A 3).transpose
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc g gi, hmul2, Matrix.one_mul]
    have h12 : (A 1 * G 1) * (A 2 * G 2).transpose = A 1 * (A 2).transpose := by
      change (A 1 * gi.transpose) * (A 2 * g).transpose = A 1 * (A 2).transpose
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gi.transpose g.transpose,
        ← Matrix.transpose_mul, hmul2, Matrix.transpose_one, Matrix.one_mul]
    have h30 : (A 3 * G 3) * (A 0 * G 0).transpose = A 3 * (A 0).transpose := by
      change (A 3 * gi.transpose) * (A 0 * g).transpose = A 3 * (A 0).transpose
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gi.transpose g.transpose,
        ← Matrix.transpose_mul, hmul2, Matrix.transpose_one, Matrix.one_mul]
    rw [h01, h23, h12, h30]

lemma c13_det_conjTranspose_mul_re (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((M.conjTranspose * M).det).re = M.det.re ^ 2 + M.det.im ^ 2 := by
  have hdet_conj : M.conjTranspose.det = star M.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.conjTranspose_apply, star_sub, star_mul]
    ring
  rw [Matrix.det_mul, hdet_conj, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma c13_conjTranspose_mul_trace_pos (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det ≠ 0) :
    0 < (((M.conjTranspose * M) 0 0).re + ((M.conjTranspose * M) 1 1).re) / 2 := by
  have hP00 : ((M.conjTranspose * M) 0 0).re =
      (M 0 0).re ^ 2 + (M 0 0).im ^ 2 + (M 1 0).re ^ 2 + (M 1 0).im ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hP11 : ((M.conjTranspose * M) 1 1).re =
      (M 0 1).re ^ 2 + (M 0 1).im ^ 2 + (M 1 1).re ^ 2 + (M 1 1).im ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  by_contra hle
  have hle' : ((M.conjTranspose * M) 0 0).re + ((M.conjTranspose * M) 1 1).re ≤ 0 := by
    linarith only [not_lt.mp hle]
  have h00r : (M 0 0).re ^ 2 = 0 := by
    linarith only [hP00, hP11, hle', sq_nonneg (M 0 0).re, sq_nonneg (M 0 0).im,
      sq_nonneg (M 1 0).re, sq_nonneg (M 1 0).im, sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im,
      sq_nonneg (M 1 1).re, sq_nonneg (M 1 1).im]
  have h00i : (M 0 0).im ^ 2 = 0 := by
    linarith only [hP00, hP11, hle', sq_nonneg (M 0 0).re, sq_nonneg (M 0 0).im,
      sq_nonneg (M 1 0).re, sq_nonneg (M 1 0).im, sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im,
      sq_nonneg (M 1 1).re, sq_nonneg (M 1 1).im]
  have h10r : (M 1 0).re ^ 2 = 0 := by
    linarith only [hP00, hP11, hle', sq_nonneg (M 0 0).re, sq_nonneg (M 0 0).im,
      sq_nonneg (M 1 0).re, sq_nonneg (M 1 0).im, sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im,
      sq_nonneg (M 1 1).re, sq_nonneg (M 1 1).im]
  have h10i : (M 1 0).im ^ 2 = 0 := by
    linarith only [hP00, hP11, hle', sq_nonneg (M 0 0).re, sq_nonneg (M 0 0).im,
      sq_nonneg (M 1 0).re, sq_nonneg (M 1 0).im, sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im,
      sq_nonneg (M 1 1).re, sq_nonneg (M 1 1).im]
  apply hdet
  rw [Matrix.det_fin_two]
  have hM00 : M 0 0 = 0 := Complex.ext (sq_eq_zero_iff.mp h00r) (sq_eq_zero_iff.mp h00i)
  have hM10 : M 1 0 = 0 := Complex.ext (sq_eq_zero_iff.mp h10r) (sq_eq_zero_iff.mp h10i)
  rw [hM00, hM10]
  ring

noncomputable def c13_blochVec (P : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => (P 1 0).re / t
  | ⟨1, _⟩ => (P 1 0).im / t
  | ⟨2, _⟩ => (P 0 0).re / t - 1

lemma c13_scale_herm_eq_bloch (P : Matrix (Fin 2) (Fin 2) ℂ)
    (h00i : (P 0 0).im = 0) (h11i : (P 1 1).im = 0)
    (h01r : (P 0 1).re = (P 1 0).re) (h01i : (P 0 1).im = -(P 1 0).im)
    (t : ℝ) (ht_eq : t = ((P 0 0).re + (P 1 1).re) / 2) (ht_pos : 0 < t) :
    ((t⁻¹ : ℝ) : ℂ) • P = c13_blochMat (c13_blochVec P t) := by
  ext i j
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
  rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;> apply Complex.ext
  · simp only [c13_blochMat, c13_blochVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h00i, zero_mul, sub_zero]
    rw [div_eq_mul_inv]
    ring
  · simp only [c13_blochMat, c13_blochVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h00i, zero_mul, mul_zero, add_zero]
  · simp only [c13_blochMat, c13_blochVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, h01r, zero_mul, mul_zero, sub_zero]
    rw [div_eq_mul_inv]
    ring
  · simp only [c13_blochMat, c13_blochVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, h01i, zero_mul, mul_zero, add_zero, mul_one, zero_sub]
    rw [div_eq_mul_inv]
    ring
  · simp only [c13_blochMat, c13_blochVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
    rw [div_eq_mul_inv]
    ring
  · simp only [c13_blochMat, c13_blochVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero, mul_one, zero_add]
    rw [div_eq_mul_inv]
    ring
  · simp only [c13_blochMat, c13_blochVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h11i, zero_mul, sub_zero]
    have hP11_eq : (P 1 1).re = 2 * t - (P 0 0).re := by linarith only [ht_eq]
    rw [hP11_eq, div_eq_mul_inv]
    calc t⁻¹ * (2 * t - (P 0 0).re) = 2 * (t⁻¹ * t) - (P 0 0).re * t⁻¹ := by ring
      _ = 1 - ((P 0 0).re * t⁻¹ - 1) := by rw [inv_mul_cancel₀ ht_ne]; ring
  · simp only [c13_blochMat, c13_blochVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h11i, zero_mul, mul_zero, add_zero]

lemma c13_conjTranspose_mul_eq_bloch (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : IsUnit M) :
    ∃ (r : ℝ) (u : Fin 3 → ℝ), 0 < r ∧ c13_normSq3 u < 1 ∧
      ((r : ℂ) • M).conjTranspose * ((r : ℂ) • M) = c13_blochMat u := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := M.conjTranspose * M
  have hdet_ne : M.det ≠ 0 := by
    rcases hM with ⟨U, rfl⟩
    intro h0
    have h1 : (U.val * U.inv).det = (1 : Matrix (Fin 2) (Fin 2) ℂ).det := by rw [U.val_inv]
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hdet_pos : 0 < M.det.re ^ 2 + M.det.im ^ 2 := by
    by_contra hle
    have hle' : M.det.re ^ 2 + M.det.im ^ 2 ≤ 0 := not_lt.mp hle
    have hre : M.det.re ^ 2 = 0 := by linarith only [hle', sq_nonneg M.det.re, sq_nonneg M.det.im]
    have him : M.det.im ^ 2 = 0 := by linarith only [hle', sq_nonneg M.det.re, sq_nonneg M.det.im]
    exact hdet_ne (Complex.ext (sq_eq_zero_iff.mp hre) (sq_eq_zero_iff.mp him))
  have hP00_im : (P 0 0).im = 0 := by
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hP11_im : (P 1 1).im = 0 := by
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hP01_re : (P 0 1).re = (P 1 0).re := by
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hP01_im : (P 0 1).im = -(P 1 0).im := by
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  let t : ℝ := ((P 0 0).re + (P 1 1).re) / 2
  have ht_pos : 0 < t := c13_conjTranspose_mul_trace_pos M hdet_ne
  let r : ℝ := (Real.sqrt t)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr ht_pos)
  have hr_sq : r * r = t⁻¹ := by
    apply mul_left_cancel₀ (ne_of_gt ht_pos)
    rw [mul_inv_cancel₀ (ne_of_gt ht_pos)]
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht_pos)
    have hsr : Real.sqrt t * r = 1 := mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr ht_pos))
    calc t * (r * r) = (Real.sqrt t * Real.sqrt t) * (r * r) := by rw [hsq]
      _ = (Real.sqrt t * r) * (Real.sqrt t * r) := by ring
      _ = 1 := by rw [hsr, mul_one]
  have hscale : ((r : ℂ) • M).conjTranspose * ((r : ℂ) • M) = ((r * r : ℝ) : ℂ) • P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal, Fin.sum_univ_two,
      Complex.ofReal_mul]
    ring
  let u : Fin 3 → ℝ := c13_blochVec P t
  have hmat : ((r : ℂ) • M).conjTranspose * ((r : ℂ) • M) = c13_blochMat u := by
    rw [hscale, hr_sq]
    exact c13_scale_herm_eq_bloch P hP00_im hP11_im hP01_re hP01_im t rfl ht_pos
  have hu_lt : c13_normSq3 u < 1 := by
    have hdet_eq : (c13_blochMat u).det = (((r * r) ^ 2 : ℝ) : ℂ) * P.det := by
      rw [← hmat, hscale, Matrix.det_smul, Fintype.card_fin, Complex.ofReal_pow]
    rw [c13_blochMat_det] at hdet_eq
    have hre := congr_arg Complex.re hdet_eq
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    dsimp only [P] at hre
    rw [c13_det_conjTranspose_mul_re] at hre
    have hrr : 0 < (r * r) ^ 2 := sq_pos_of_pos (mul_pos hr_pos hr_pos)
    have hprod : 0 < (r * r) ^ 2 * (M.det.re ^ 2 + M.det.im ^ 2) := mul_pos hrr hdet_pos
    linarith only [hre, hprod]
  exact ⟨r, u, hr_pos, hu_lt, hmat⟩

theorem c13_bmix_refutes_target_3_of_222
    (h_single : squareCroftonSup Bmix ≤ (222 : ℝ) / 100) :
    ¬ (∀ (d₁ d₂ : Fin 4 → ℕ) (T : Tensor 4 d₁) (U : Tensor 4 d₂),
        T ≠ 0 → U ≠ 0 →
        squareCroftonSup (tensorProd T U) =
          squareCroftonSup T + squareCroftonSup U) := by
  intro h_add
  have hlt := c12_bmix_strict_superadd_of_single_222 h_single
  have heq := h_add (fun _ => 2) (fun _ => 2) Bmix Bmix qte_Bmix_ne_zero qte_Bmix_ne_zero
  linarith

def c13_flipY (u : Fin 3 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => u 0
  | ⟨1, _⟩ => -u 1
  | ⟨2, _⟩ => u 2

lemma c13_flipY_flipY (u : Fin 3 → ℝ) : c13_flipY (c13_flipY u) = u := by
  funext i
  fin_cases i <;> (simp only [c13_flipY, neg_neg]; rfl)

lemma c13_normSq3_flipY (u : Fin 3 → ℝ) : c13_normSq3 (c13_flipY u) = c13_normSq3 u := by
  unfold c13_normSq3 c13_dot3 c13_flipY
  ring

lemma c13_blochMat_transpose (u : Fin 3 → ℝ) :
    (c13_blochMat u).transpose = c13_blochMat (c13_flipY u) := by
  ext i j
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
  rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
    (simp only [c13_blochMat, c13_flipY, Matrix.transpose_apply, Matrix.of_apply,
      Complex.ofReal_neg] <;> ring)

lemma c13_bmix_filter_reduce_bloch (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hA : localInvertible A) :
    ∃ (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ) (c : ℝ),
      0 < c ∧ c13_normSq3 u₁ < 1 ∧ c13_normSq3 u₂ < 1 ∧ c13_normSq3 u₃ < 1 ∧
      B 0 = 1 ∧
      (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose ∧
      (B 2).conjTranspose * B 2 = c13_blochMat u₂ ∧
      (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose ∧
      ∀ idx, localFilterAct B Bmix idx = (c : ℂ) * localFilterAct A Bmix idx := by
  rcases c13_bmix_filter_reduce_A0 A hA with ⟨A', hA'0, hA'_inv, hA'_eq⟩
  rcases c13_conjTranspose_mul_eq_bloch (A' 1) (hA'_inv 1) with ⟨r1, v1, hr1, hv1, hmat1⟩
  rcases c13_conjTranspose_mul_eq_bloch (A' 2) (hA'_inv 2) with ⟨r2, u2, hr2, hu2, hmat2⟩
  rcases c13_conjTranspose_mul_eq_bloch (A' 3) (hA'_inv 3) with ⟨r3, v3, hr3, hv3, hmat3⟩
  let B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
    | ⟨0, _⟩ => A' 0
    | ⟨1, _⟩ => (r1 : ℂ) • A' 1
    | ⟨2, _⟩ => (r2 : ℂ) • A' 2
    | ⟨3, _⟩ => (r3 : ℂ) • A' 3
  refine ⟨B, c13_flipY v1, u2, c13_flipY v3, r1 * r2 * r3, mul_pos (mul_pos hr1 hr2) hr3,
    ?_, hu2, ?_, hA'0, ?_, hmat2, ?_, ?_⟩
  · rw [c13_normSq3_flipY]; exact hv1
  · rw [c13_normSq3_flipY]; exact hv3
  · rw [c13_blochMat_transpose, c13_flipY_flipY]; exact hmat1
  · rw [c13_blochMat_transpose, c13_flipY_flipY]; exact hmat3
  · intro idx
    rw [← hA'_eq, c13_localFilterAct_bmix_eq, c13_localFilterAct_bmix_eq]
    change (A' 0 * ((r1 : ℂ) • A' 1).transpose) (idx 0) (idx 1) *
        (((r2 : ℂ) • A' 2) * ((r3 : ℂ) • A' 3).transpose) (idx 2) (idx 3) +
      (((r1 : ℂ) • A' 1) * ((r2 : ℂ) • A' 2).transpose) (idx 1) (idx 2) *
        (((r3 : ℂ) • A' 3) * (A' 0).transpose) (idx 3) (idx 0) = _
    simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_mul]
    ring

lemma c13_blochMat_trace (u : Fin 3 → ℝ) :
    Matrix.trace (c13_blochMat u) = 2 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, c13_blochMat, Matrix.of_apply,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
  ring

lemma c13_blochMat_mul_trace (u v : Fin 3 → ℝ) :
    Matrix.trace (c13_blochMat u * c13_blochMat v) = ((2 * (1 + c13_dot3 u v) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, c13_blochMat,
    Matrix.of_apply, c13_dot3]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
      Complex.sub_im]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.mul_re,
      Complex.sub_re]
    ring

lemma c13_blochMat_mul3_trace_re (u v w : Fin 3 → ℝ) :
    (Matrix.trace (c13_blochMat u * c13_blochMat v * c13_blochMat w)).re =
      2 * (1 + c13_dot3 u v + c13_dot3 v w + c13_dot3 u w) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, c13_blochMat,
    Matrix.of_apply, c13_dot3, Complex.add_re, Complex.mul_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, Complex.sub_im]
  ring

lemma c13_pair_contraction (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i : Fin 2, ∑ j : Fin 2,
      star ((X * Y.transpose) i j) * (X * Y.transpose) i j =
    Matrix.trace ((X.conjTranspose * X) * (Y.conjTranspose * Y).transpose) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul]
  ring

lemma c13_cross_contraction (B0 B1 B2 B3 : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i0 : Fin 2, ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
      star ((B0 * B1.transpose) i0 i1 * (B2 * B3.transpose) i2 i3) *
        ((B1 * B2.transpose) i1 i2 * (B3 * B0.transpose) i3 i0) =
    Matrix.trace ((B0.conjTranspose * B0).transpose * (B1.conjTranspose * B1) *
      (B2.conjTranspose * B2).transpose * (B3.conjTranspose * B3)) := by
  have hsum4 : ∀ (f0 f1 f2 f3 : Fin 2 → ℂ),
      (∑ a : Fin 2, f0 a) * (∑ b : Fin 2, f1 b) * (∑ c : Fin 2, f2 c) * (∑ d : Fin 2, f3 d) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, f0 a * f1 b * f2 c * f3 d := by
    intro f0 f1 f2 f3
    simp only [Fin.sum_univ_two]
    ring
  have htrace4 : ∀ (Q0 Q1 Q2 Q3 : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.trace (Q0.transpose * Q1 * Q2.transpose * Q3) =
      ∑ l : Fin 2, ∑ n : Fin 2, ∑ k : Fin 2, ∑ m : Fin 2,
        Q0 n m * Q1 n k * Q2 l k * Q3 l m := by
    intro Q0 Q1 Q2 Q3
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
    ring
  let F : (Fin 2 × Fin 2 × Fin 2 × Fin 2) → (Fin 2 × Fin 2 × Fin 2 × Fin 2) → ℂ := fun i j =>
    (star (B0 i.1 j.2.1) * B0 i.1 j.2.2.2) *
    (star (B1 i.2.1 j.2.1) * B1 i.2.1 j.2.2.1) *
    (star (B2 i.2.2.1 j.1) * B2 i.2.2.1 j.2.2.1) *
    (star (B3 i.2.2.2 j.1) * B3 i.2.2.2 j.2.2.2)
  have hL :
      (∑ i0 : Fin 2, ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
        star ((B0 * B1.transpose) i0 i1 * (B2 * B3.transpose) i2 i3) *
          ((B1 * B2.transpose) i1 i2 * (B3 * B0.transpose) i3 i0)) =
      ∑ i : Fin 2 × Fin 2 × Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2 × Fin 2 × Fin 2, F i j := by
    simp only [Fintype.sum_prod_type, F]
    refine Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun i1 _ =>
      Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ => ?_
    rw [star_mul, ← mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, star_sum, star_mul]
    rw [hsum4]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  have hR :
      Matrix.trace ((B0.conjTranspose * B0).transpose * (B1.conjTranspose * B1) *
        (B2.conjTranspose * B2).transpose * (B3.conjTranspose * B3)) =
      ∑ j : Fin 2 × Fin 2 × Fin 2 × Fin 2, ∑ i : Fin 2 × Fin 2 × Fin 2 × Fin 2, F i j := by
    rw [htrace4]
    simp only [Fintype.sum_prod_type, F]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hsum4]
  rw [hL, hR, Finset.sum_comm]

lemma c13_bmix_normSq_eq_D
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ)
    (h0 : B 0 = 1)
    (h1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (h2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (h3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    ∑ idx : Fin 4 → Fin 2,
      star (localFilterAct B Bmix idx) * localFilterAct B Bmix idx =
    ((c13_D u₁ u₂ u₃ : ℝ) : ℂ) := by
  let X01 := B 0 * (B 1).transpose
  let X23 := B 2 * (B 3).transpose
  let X12 := B 1 * (B 2).transpose
  let X30 := B 3 * (B 0).transpose
  have hsplit :
      (∑ idx : Fin 4 → Fin 2,
        star (localFilterAct B Bmix idx) * localFilterAct B Bmix idx) =
      (∑ i0 : Fin 2, ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
        star (X01 i0 i1 * X23 i2 i3) * (X01 i0 i1 * X23 i2 i3)) +
      (∑ i0 : Fin 2, ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
        star (X12 i1 i2 * X30 i3 i0) * (X12 i1 i2 * X30 i3 i0)) +
      (∑ i0 : Fin 2, ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
        star (X01 i0 i1 * X23 i2 i3) * (X12 i1 i2 * X30 i3 i0)) +
      (∑ i0 : Fin 2, ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
        star (X12 i1 i2 * X30 i3 i0) * (X01 i0 i1 * X23 i2 i3)) := by
    rw [← Equiv.sum_comp c13_fin4FunEquiv]
    simp only [c13_fin4FunEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type,
      c13_localFilterAct_bmix_eq, c13_tuple4, X01, X23, X12, X30,
      star_add, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  have hT1 :
      (∑ i0 : Fin 2, ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
        star (X01 i0 i1 * X23 i2 i3) * (X01 i0 i1 * X23 i2 i3)) =
      Matrix.trace (((B 0).conjTranspose * B 0) * ((B 1).conjTranspose * B 1).transpose) *
        Matrix.trace (((B 2).conjTranspose * B 2) * ((B 3).conjTranspose * B 3).transpose) := by
    rw [← c13_pair_contraction (B 0) (B 1), ← c13_pair_contraction (B 2) (B 3)]
    simp only [X01, X23, Fin.sum_univ_two, star_mul]
    ring
  have hT2 :
      (∑ i0 : Fin 2, ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
        star (X12 i1 i2 * X30 i3 i0) * (X12 i1 i2 * X30 i3 i0)) =
      Matrix.trace (((B 1).conjTranspose * B 1) * ((B 2).conjTranspose * B 2).transpose) *
        Matrix.trace (((B 3).conjTranspose * B 3) * ((B 0).conjTranspose * B 0).transpose) := by
    rw [← c13_pair_contraction (B 1) (B 2), ← c13_pair_contraction (B 3) (B 0)]
    simp only [X12, X30, Fin.sum_univ_two, star_mul]
    ring
  have hT3 := c13_cross_contraction (B 0) (B 1) (B 2) (B 3)
  have hT4 :
      (∑ i0 : Fin 2, ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
        star (X12 i1 i2 * X30 i3 i0) * (X01 i0 i1 * X23 i2 i3)) =
      star (∑ i0 : Fin 2, ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
        star (X01 i0 i1 * X23 i2 i3) * (X12 i1 i2 * X30 i3 i0)) := by
    simp only [star_sum, star_mul, star_star]
  have htr_T : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace M.transpose = Matrix.trace M := fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.transpose_apply]
  have hadd_star : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := fun z => by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re]; ring
    · simp only [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.ofReal_im]; ring
  have hP0 : (B 0).conjTranspose * B 0 = 1 := by
    rw [h0, Matrix.conjTranspose_one, Matrix.one_mul]
  rw [hsplit, hT1, hT2, hT4, hT3, hP0, h1, h2, h3]
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_transpose]
  have htr12 : Matrix.trace ((c13_blochMat u₁).transpose * (c13_blochMat u₂).transpose) =
      Matrix.trace (c13_blochMat u₂ * c13_blochMat u₁) := by
    rw [← Matrix.transpose_mul, htr_T]
  have htr321 :
      Matrix.trace ((c13_blochMat u₁).transpose * (c13_blochMat u₂).transpose *
        (c13_blochMat u₃).transpose) =
      Matrix.trace (c13_blochMat u₃ * c13_blochMat u₂ * c13_blochMat u₁) := by
    have hmul : (c13_blochMat u₁).transpose * (c13_blochMat u₂).transpose *
        (c13_blochMat u₃).transpose =
        (c13_blochMat u₃ * c13_blochMat u₂ * c13_blochMat u₁).transpose := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmul, htr_T]
  rw [htr12, htr_T, htr321, add_assoc, hadd_star,
    c13_blochMat_trace, c13_blochMat_trace,
    c13_blochMat_mul_trace, c13_blochMat_mul_trace, c13_blochMat_mul3_trace_re]
  apply Complex.ext
  · simp only [c13_D, c13_dot3, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  · simp only [c13_D, c13_dot3, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring

noncomputable def c14_unnormRDM {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) :
    Matrix (∀ s : {s : Fin n // s ∈ L}, Fin (dim s.1))
      (∀ s : {s : Fin n // s ∈ L}, Fin (dim s.1)) ℂ :=
  fun a₁ a₂ =>
    ∑ b : (∀ s : {s : Fin n // s ∉ L}, Fin (dim s.1)),
      T (combineIdx L a₁ b) * star (T (combineIdx L a₂ b))

lemma c14_rdm_eq_unnorm_div {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n))
    (a₁ a₂ : ∀ s : {s : Fin n // s ∈ L}, Fin (dim s.1)) :
    reducedDensityMatrix T L a₁ a₂ =
      c14_unnormRDM T L a₁ a₂ / (tensorNormSq T : ℂ) := by
  have hnn : 0 ≤ tensorNormSq T := by
    unfold tensorNormSq
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold reducedDensityMatrix c14_unnormRDM normalizeTensor
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
  rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]

lemma c14_rdm_purity_eq_unnorm {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) :
    (Matrix.trace (reducedDensityMatrix T L * reducedDensityMatrix T L)).re =
      (Matrix.trace (c14_unnormRDM T L * c14_unnormRDM T L)).re / (tensorNormSq T) ^ 2 := by
  have htr : Matrix.trace (reducedDensityMatrix T L * reducedDensityMatrix T L) =
      Matrix.trace (c14_unnormRDM T L * c14_unnormRDM T L) / ((tensorNormSq T : ℂ) ^ 2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, c14_rdm_eq_unnorm_div]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [div_mul_div_comm, sq]
  rw [htr, ← Complex.ofReal_pow, Complex.div_ofReal_re]

lemma c14_tensorNormSq_eq_sum_star_re {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) :
    tensorNormSq T = (∑ idx, star (T idx) * T idx).re := by
  unfold tensorNormSq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma c14_bmix_tensorNormSq_eq_D (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ)
    (h0 : B 0 = 1)
    (h1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (h2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (h3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    tensorNormSq (localFilterAct B Bmix) = c13_D u₁ u₂ u₃ := by
  rw [c14_tensorNormSq_eq_sum_star_re, c13_bmix_normSq_eq_D B u₁ u₂ u₃ h0 h1 h2 h3,
    Complex.ofReal_re]

def c14_equivSingleton (k : Fin 4) :
    Fin 2 ≃ ({s : Fin 4 // s ∈ ({k} : Finset (Fin 4))} → Fin 2) where
  toFun a _ := a
  invFun f := f ⟨k, Finset.mem_singleton_self k⟩
  left_inv _ := rfl
  right_inv f := by
    funext ⟨s, hs⟩
    have hsk : s = k := Finset.mem_singleton.mp hs
    subst hsk
    rfl

def c14_equivPair {i j : Fin 4} (hij : i ≠ j) :
    Fin 2 × Fin 2 ≃ ({s : Fin 4 // s ∈ ({i, j} : Finset (Fin 4))} → Fin 2) where
  toFun p s := if s.1 = i then p.1 else p.2
  invFun f := (f ⟨i, Finset.mem_insert_self i {j}⟩,
               f ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
  left_inv := fun ⟨_, _⟩ => Prod.ext
    (by dsimp; rw [if_pos rfl])
    (by dsimp; rw [if_neg hij.symm])
  right_inv f := by
    funext ⟨s, hs⟩
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · dsimp; rw [if_pos rfl]
    · have hsj : s = j := Finset.mem_singleton.mp hs'
      subst hsj
      dsimp; rw [if_neg hij.symm]

def c15_hermMat (α : ℝ) (w : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ((α + w 2 : ℝ) : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => (w 0 : ℂ) - (w 1 : ℂ) * Complex.I
    | ⟨1, _⟩, ⟨0, _⟩ => (w 0 : ℂ) + (w 1 : ℂ) * Complex.I
    | ⟨1, _⟩, ⟨1, _⟩ => ((α - w 2 : ℝ) : ℂ)

lemma c15_hermMat_apply00 (α : ℝ) (w : Fin 3 → ℝ) :
    c15_hermMat α w 0 0 = ((α + w 2 : ℝ) : ℂ) := rfl

lemma c15_hermMat_apply01 (α : ℝ) (w : Fin 3 → ℝ) :
    c15_hermMat α w 0 1 = (w 0 : ℂ) - (w 1 : ℂ) * Complex.I := rfl

lemma c15_hermMat_apply10 (α : ℝ) (w : Fin 3 → ℝ) :
    c15_hermMat α w 1 0 = (w 0 : ℂ) + (w 1 : ℂ) * Complex.I := rfl

lemma c15_hermMat_apply11 (α : ℝ) (w : Fin 3 → ℝ) :
    c15_hermMat α w 1 1 = ((α - w 2 : ℝ) : ℂ) := rfl

lemma c15_blochMat_apply00 (u : Fin 3 → ℝ) :
    c13_blochMat u 0 0 = ((1 + u 2 : ℝ) : ℂ) := rfl

lemma c15_blochMat_apply01 (u : Fin 3 → ℝ) :
    c13_blochMat u 0 1 = (u 0 : ℂ) - (u 1 : ℂ) * Complex.I := rfl

lemma c15_blochMat_apply10 (u : Fin 3 → ℝ) :
    c13_blochMat u 1 0 = (u 0 : ℂ) + (u 1 : ℂ) * Complex.I := rfl

lemma c15_blochMat_apply11 (u : Fin 3 → ℝ) :
    c13_blochMat u 1 1 = ((1 - u 2 : ℝ) : ℂ) := rfl

lemma c15_one_apply00 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := rfl

lemma c15_one_apply01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := rfl

lemma c15_one_apply10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := rfl

lemma c15_one_apply11 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := rfl

lemma c15_hermMat_one (u : Fin 3 → ℝ) :
    c15_hermMat 1 u = c13_blochMat u := rfl

lemma c15_blochMat_sq (u : Fin 3 → ℝ) :
    c13_blochMat u * c13_blochMat u =
    c15_hermMat (1 + c13_normSq3 u) (fun i => 2 * u i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      c15_blochMat_apply00, c15_blochMat_apply01, c15_blochMat_apply10, c15_blochMat_apply11,
      c15_hermMat_apply00, c15_hermMat_apply01, c15_hermMat_apply10, c15_hermMat_apply11]
     apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, c13_normSq3, c13_dot3] <;>
      ring)

lemma c15_blochMat_symProd2 (x y : Fin 3 → ℝ) :
    c13_blochMat x * c13_blochMat y + c13_blochMat y * c13_blochMat x =
    c15_hermMat (2 * (1 + c13_dot3 x y)) (fun i => 2 * (x i + y i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue,
      c15_blochMat_apply00, c15_blochMat_apply01, c15_blochMat_apply10, c15_blochMat_apply11,
      c15_hermMat_apply00, c15_hermMat_apply01, c15_hermMat_apply10, c15_hermMat_apply11]
     apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, c13_dot3] <;>
      ring)

lemma c15_blochMat_symProd3 (x y z : Fin 3 → ℝ) :
    c13_blochMat x * c13_blochMat y * c13_blochMat z +
    c13_blochMat z * c13_blochMat y * c13_blochMat x =
    c15_hermMat (2 * (1 + c13_dot3 x y + c13_dot3 y z + c13_dot3 x z))
      (fun i => 2 * ((1 + c13_dot3 y z) * x i + (1 - c13_dot3 x z) * y i +
        (1 + c13_dot3 x y) * z i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue,
      c15_blochMat_apply00, c15_blochMat_apply01, c15_blochMat_apply10, c15_blochMat_apply11,
      c15_hermMat_apply00, c15_hermMat_apply01, c15_hermMat_apply10, c15_hermMat_apply11]
     apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, c13_dot3] <;>
      ring)

lemma c15_trace_sq_bloch_herm (v : Fin 3 → ℝ) (α : ℝ) (w : Fin 3 → ℝ) :
    (Matrix.trace ((c13_blochMat v * c15_hermMat α w) ^ 2)).re =
    2 * (α ^ 2 * (1 + c13_normSq3 v) + 4 * α * c13_dot3 v w +
      2 * (c13_dot3 v w) ^ 2 + (1 - c13_normSq3 v) * c13_normSq3 w) := by
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Fin.isValue,
    c15_blochMat_apply00, c15_blochMat_apply01, c15_blochMat_apply10, c15_blochMat_apply11,
    c15_hermMat_apply00, c15_hermMat_apply01, c15_hermMat_apply10, c15_hermMat_apply11,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, c13_normSq3, c13_dot3]
  ring

lemma c15_trace_sq_herm (α : ℝ) (w : Fin 3 → ℝ) :
    (Matrix.trace (c15_hermMat α w * c15_hermMat α w)).re =
    2 * (α ^ 2 + c13_normSq3 w) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.isValue,
    c15_hermMat_apply00, c15_hermMat_apply01, c15_hermMat_apply10, c15_hermMat_apply11,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, c13_normSq3, c13_dot3]
  ring

def c15_N0 (u₁ u₂ u₃ : Fin 3 → ℝ) : ℝ :=
  let r1 := c13_normSq3 u₁; let r2 := c13_normSq3 u₂; let r3 := c13_normSq3 u₃
  let a := c13_dot3 u₁ u₂; let b := c13_dot3 u₁ u₃; let c := c13_dot3 u₂ u₃
  32 * a ^ 2 * r3 + 32 * a ^ 2 + 64 * a * b + 128 * a * c + 64 * a * r3 + 128 * a +
    8 * b ^ 2 * r2 + 8 * b ^ 2 + 64 * b * c - 16 * b * r2 + 112 * b +
    32 * c ^ 2 * r1 + 32 * c ^ 2 + 64 * c * r1 + 128 * c +
    32 * r1 + 8 * r2 + 32 * r3 + 72

def c15_N1_site (u₁ u₂ u₃ : Fin 3 → ℝ) : ℝ :=
  let r1 := c13_normSq3 u₁; let r2 := c13_normSq3 u₂; let r3 := c13_normSq3 u₃
  let a := c13_dot3 u₁ u₂; let b := c13_dot3 u₁ u₃; let c := c13_dot3 u₂ u₃
  64 * a ^ 2 + 64 * a * b + 128 * a * c + 192 * a + 16 * b ^ 2 + 64 * b * c + 96 * b +
    32 * c ^ 2 * r1 + 32 * c ^ 2 + 64 * c * r1 + 128 * c -
    32 * r1 * r2 - 8 * r1 * r3 + 72 * r1 + 32 * r2 + 8 * r3 + 72

def c15_N2_site (u₁ u₂ u₃ : Fin 3 → ℝ) : ℝ :=
  let r1 := c13_normSq3 u₁; let r2 := c13_normSq3 u₂; let r3 := c13_normSq3 u₃
  let a := c13_dot3 u₁ u₂; let b := c13_dot3 u₁ u₃; let c := c13_dot3 u₂ u₃
  64 * a ^ 2 + 64 * a * b + 128 * a * c + 192 * a +
    8 * b ^ 2 * r2 + 8 * b ^ 2 + 64 * b * c - 16 * b * r2 + 112 * b +
    64 * c ^ 2 + 192 * c - 32 * r1 * r2 + 32 * r1 - 32 * r2 * r3 + 72 * r2 + 32 * r3 + 72

def c15_N3_site (u₁ u₂ u₃ : Fin 3 → ℝ) : ℝ :=
  let r1 := c13_normSq3 u₁; let r2 := c13_normSq3 u₂; let r3 := c13_normSq3 u₃
  let a := c13_dot3 u₁ u₂; let b := c13_dot3 u₁ u₃; let c := c13_dot3 u₂ u₃
  32 * a ^ 2 * r3 + 32 * a ^ 2 + 64 * a * b + 128 * a * c + 64 * a * r3 + 128 * a +
    16 * b ^ 2 + 64 * b * c + 96 * b + 64 * c ^ 2 + 192 * c -
    8 * r1 * r3 + 8 * r1 - 32 * r2 * r3 + 32 * r2 + 72 * r3 + 72

def c15_N1 (u₁ u₂ u₃ : Fin 3 → ℝ) : ℝ :=
  c15_N0 u₁ u₂ u₃ + c15_N1_site u₁ u₂ u₃ + c15_N2_site u₁ u₂ u₃ + c15_N3_site u₁ u₂ u₃

def c15_N01 (u₁ u₂ u₃ : Fin 3 → ℝ) : ℝ :=
  let r1 := c13_normSq3 u₁; let r2 := c13_normSq3 u₂; let r3 := c13_normSq3 u₃
  let a := c13_dot3 u₁ u₂; let b := c13_dot3 u₁ u₃; let c := c13_dot3 u₂ u₃
  32 * a ^ 2 * r3 + 32 * a ^ 2 + 64 * a * b + 128 * a * c + 64 * a * r3 + 128 * a +
    8 * b ^ 2 * r2 + 8 * b ^ 2 + 64 * b * c - 16 * b * r2 + 112 * b +
    64 * c ^ 2 + 192 * c - 20 * r1 * r2 * r3 - 12 * r1 * r2 + 12 * r1 * r3 +
    20 * r1 + 20 * r2 * r3 + 20 * r2 + 20 * r3 + 84

def c15_N12 (u₁ u₂ u₃ : Fin 3 → ℝ) : ℝ :=
  let r1 := c13_normSq3 u₁; let r2 := c13_normSq3 u₂; let r3 := c13_normSq3 u₃
  let a := c13_dot3 u₁ u₂; let b := c13_dot3 u₁ u₃; let c := c13_dot3 u₂ u₃
  64 * a ^ 2 + 64 * a * b + 128 * a * c + 192 * a +
    8 * b ^ 2 * r2 + 8 * b ^ 2 + 64 * b * c - 16 * b * r2 + 112 * b +
    32 * c ^ 2 * r1 + 32 * c ^ 2 + 64 * c * r1 + 128 * c -
    20 * r1 * r2 * r3 + 20 * r1 * r2 + 12 * r1 * r3 + 20 * r1 -
    12 * r2 * r3 + 20 * r2 + 20 * r3 + 84

def c15_N2 (u₁ u₂ u₃ : Fin 3 → ℝ) : ℝ :=
  c15_N01 u₁ u₂ u₃ + c15_N12 u₁ u₂ u₃

def c15_W0 (u₁ u₂ u₃ : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * (1 + c13_dot3 u₂ u₃) : ℝ) : ℂ) • c13_blochMat u₁ +
  ((2 * (1 + c13_dot3 u₁ u₂) : ℝ) : ℂ) • c13_blochMat u₃ +
  (c13_blochMat u₁ * c13_blochMat u₂ * c13_blochMat u₃ +
   c13_blochMat u₃ * c13_blochMat u₂ * c13_blochMat u₁)

def c15_W1 (u₂ u₃ : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * (1 + c13_dot3 u₂ u₃) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
  ((2 : ℝ) : ℂ) • c13_blochMat u₂ +
  (c13_blochMat u₂ * c13_blochMat u₃ + c13_blochMat u₃ * c13_blochMat u₂)

def c15_W2 (u₁ u₃ : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℝ) : ℂ) • c13_blochMat u₁ + ((2 : ℝ) : ℂ) • c13_blochMat u₃ +
  (c13_blochMat u₁ * c13_blochMat u₃ + c13_blochMat u₃ * c13_blochMat u₁)

def c15_W3 (u₁ u₂ : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℝ) : ℂ) • c13_blochMat u₂ +
  ((2 * (1 + c13_dot3 u₁ u₂) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
  (c13_blochMat u₁ * c13_blochMat u₂ + c13_blochMat u₂ * c13_blochMat u₁)

lemma c15_W0_eq_hermMat (u₁ u₂ u₃ : Fin 3 → ℝ) :
    c15_W0 u₁ u₂ u₃ =
    c15_hermMat (6 + 4 * c13_dot3 u₁ u₂ + 2 * c13_dot3 u₁ u₃ + 4 * c13_dot3 u₂ u₃)
      (fun i => 4 * (1 + c13_dot3 u₂ u₃) * u₁ i + 2 * (1 - c13_dot3 u₁ u₃) * u₂ i +
        4 * (1 + c13_dot3 u₁ u₂) * u₃ i) := by
  unfold c15_W0
  rw [c15_blochMat_symProd3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue,
      c15_blochMat_apply00, c15_blochMat_apply01, c15_blochMat_apply10, c15_blochMat_apply11,
      c15_hermMat_apply00, c15_hermMat_apply01, c15_hermMat_apply10, c15_hermMat_apply11]
     apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;>
      ring)

lemma c15_W1_eq_hermMat (u₂ u₃ : Fin 3 → ℝ) :
    c15_W1 u₂ u₃ =
    c15_hermMat (6 + 4 * c13_dot3 u₂ u₃) (fun i => 4 * u₂ i + 2 * u₃ i) := by
  unfold c15_W1
  rw [c15_blochMat_symProd2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue,
      c15_one_apply00, c15_one_apply01, c15_one_apply10, c15_one_apply11,
      c15_blochMat_apply00, c15_blochMat_apply01, c15_blochMat_apply10, c15_blochMat_apply11,
      c15_hermMat_apply00, c15_hermMat_apply01, c15_hermMat_apply10, c15_hermMat_apply11]
     apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im] <;>
      ring)

lemma c15_W2_eq_hermMat (u₁ u₃ : Fin 3 → ℝ) :
    c15_W2 u₁ u₃ =
    c15_hermMat (6 + 2 * c13_dot3 u₁ u₃) (fun i => 4 * u₁ i + 4 * u₃ i) := by
  unfold c15_W2
  rw [c15_blochMat_symProd2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue,
      c15_blochMat_apply00, c15_blochMat_apply01, c15_blochMat_apply10, c15_blochMat_apply11,
      c15_hermMat_apply00, c15_hermMat_apply01, c15_hermMat_apply10, c15_hermMat_apply11]
     apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;>
      ring)

lemma c15_W3_eq_hermMat (u₁ u₂ : Fin 3 → ℝ) :
    c15_W3 u₁ u₂ =
    c15_hermMat (6 + 4 * c13_dot3 u₁ u₂) (fun i => 2 * u₁ i + 4 * u₂ i) := by
  unfold c15_W3
  rw [c15_blochMat_symProd2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue,
      c15_one_apply00, c15_one_apply01, c15_one_apply10, c15_one_apply11,
      c15_blochMat_apply00, c15_blochMat_apply01, c15_blochMat_apply10, c15_blochMat_apply11,
      c15_hermMat_apply00, c15_hermMat_apply01, c15_hermMat_apply10, c15_hermMat_apply11]
     apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im] <;>
      ring)

lemma c15_trace_sq_W0 (u₁ u₂ u₃ : Fin 3 → ℝ) :
    (Matrix.trace (c15_W0 u₁ u₂ u₃ * c15_W0 u₁ u₂ u₃)).re = c15_N0 u₁ u₂ u₃ := by
  rw [c15_W0_eq_hermMat, c15_trace_sq_herm]
  simp only [c15_N0, c13_normSq3, c13_dot3]
  ring

lemma c15_trace_sq_W1 (u₁ u₂ u₃ : Fin 3 → ℝ) :
    (Matrix.trace ((c13_blochMat u₁ * c15_W1 u₂ u₃) ^ 2)).re = c15_N1_site u₁ u₂ u₃ := by
  rw [c15_W1_eq_hermMat, c15_trace_sq_bloch_herm]
  simp only [c15_N1_site, c13_normSq3, c13_dot3]
  ring

lemma c15_trace_sq_W2 (u₁ u₂ u₃ : Fin 3 → ℝ) :
    (Matrix.trace ((c13_blochMat u₂ * c15_W2 u₁ u₃) ^ 2)).re = c15_N2_site u₁ u₂ u₃ := by
  rw [c15_W2_eq_hermMat, c15_trace_sq_bloch_herm]
  simp only [c15_N2_site, c13_normSq3, c13_dot3]
  ring

lemma c15_trace_sq_W3 (u₁ u₂ u₃ : Fin 3 → ℝ) :
    (Matrix.trace ((c13_blochMat u₃ * c15_W3 u₁ u₂) ^ 2)).re = c15_N3_site u₁ u₂ u₃ := by
  rw [c15_W3_eq_hermMat, c15_trace_sq_bloch_herm]
  simp only [c15_N3_site, c13_normSq3, c13_dot3]
  ring

def c15_kron (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j => X i.1 j.1 * Y i.2 j.2

lemma c15_kron_apply (X Y : Matrix (Fin 2) (Fin 2) ℂ) (i1 i2 j1 j2 : Fin 2) :
    c15_kron X Y (i1, i2) (j1, j2) = X i1 j1 * Y i2 j2 := rfl

def c15_ZMat (c : ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j =>
    c * (1 : Matrix (Fin 2) (Fin 2) ℂ) i.1 i.2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) j.1 j.2 +
    A i.1 j.1 * B i.2 j.2 +
    (1 : Matrix (Fin 2) (Fin 2) ℂ) i.1 i.2 * C j.1 j.2 +
    D i.1 i.2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) j.1 j.2

lemma c15_ZMat_apply (c : ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) (i1 i2 j1 j2 : Fin 2) :
    c15_ZMat c A B C D (i1, i2) (j1, j2) =
      c * (1 : Matrix (Fin 2) (Fin 2) ℂ) i1 i2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) j1 j2 +
      A i1 j1 * B i2 j2 +
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i1 i2 * C j1 j2 +
      D i1 i2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) j1 j2 := rfl

def c15_threeTerm (U V P Q C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j =>
    V i.1 i.2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) j.1 j.2 +
    P i.1 j.1 * Q i.2 j.2 +
    U i.1 i.2 * C j.1 j.2

lemma c15_threeTerm_apply (U V P Q C : Matrix (Fin 2) (Fin 2) ℂ) (i1 i2 j1 j2 : Fin 2) :
    c15_threeTerm U V P Q C (i1, i2) (j1, j2) =
      V i1 i2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) j1 j2 +
      P i1 j1 * Q i2 j2 +
      U i1 i2 * C j1 j2 := rfl

lemma c15_kron_mul_ZMat (G₁ G₂ A B C D : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    c15_kron G₁ G₂ * c15_ZMat c A B C D =
      c15_threeTerm (G₁ * G₂.transpose) (c • (G₁ * G₂.transpose) + G₁ * D * G₂.transpose)
        (G₁ * A) (G₂ * B) C := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
    c15_kron_apply, c15_ZMat_apply, c15_threeTerm_apply, Fin.isValue,
    c15_one_apply00, c15_one_apply01, c15_one_apply10, c15_one_apply11]
  ring

lemma c15_trace_sq_threeTerm (U V P Q C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (c15_threeTerm U V P Q C * c15_threeTerm U V P Q C) =
    (Matrix.trace V) ^ 2 +
    2 * Matrix.trace U * Matrix.trace (C.transpose * V) +
    (Matrix.trace (C.transpose * U)) ^ 2 +
    2 * Matrix.trace (P * V * Q.transpose) +
    2 * Matrix.trace (C.transpose * P * U * Q.transpose) +
    Matrix.trace (P * P) * Matrix.trace (Q * Q) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.transpose_apply, c15_threeTerm_apply, Fin.isValue,
    c15_one_apply00, c15_one_apply01, c15_one_apply10, c15_one_apply11]
  ring

lemma c15_trace_sq_kron_ZMat (G₁ G₂ A B C D : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    Matrix.trace ((c15_kron G₁ G₂ * c15_ZMat c A B C D) *
      (c15_kron G₁ G₂ * c15_ZMat c A B C D)) =
    let U := G₁ * G₂.transpose
    let V := c • U + G₁ * D * G₂.transpose
    let P := G₁ * A
    let Q := G₂ * B
    (Matrix.trace V) ^ 2 +
    2 * Matrix.trace U * Matrix.trace (C.transpose * V) +
    (Matrix.trace (C.transpose * U)) ^ 2 +
    2 * Matrix.trace (P * V * Q.transpose) +
    2 * Matrix.trace (C.transpose * P * U * Q.transpose) +
    Matrix.trace (P * P) * Matrix.trace (Q * Q) := by
  rw [c15_kron_mul_ZMat]
  exact c15_trace_sq_threeTerm (G₁ * G₂.transpose)
    (c • (G₁ * G₂.transpose) + G₁ * D * G₂.transpose) (G₁ * A) (G₂ * B) C

def c15_det3 (x y z : Fin 3 → ℝ) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) -
  x 1 * (y 0 * z 2 - y 2 * z 0) +
  x 2 * (y 0 * z 1 - y 1 * z 0)

lemma c15_dot3_comm (x y : Fin 3 → ℝ) : c13_dot3 x y = c13_dot3 y x := by
  simp only [c13_dot3]; ring

lemma c15_dot3_self (x : Fin 3 → ℝ) : c13_dot3 x x = c13_normSq3 x := by
  simp only [c13_dot3, c13_normSq3]

lemma c15_dot3_add_right (x y z : Fin 3 → ℝ) :
    c13_dot3 x (fun i => y i + z i) = c13_dot3 x y + c13_dot3 x z := by
  simp only [c13_dot3]; ring

lemma c15_dot3_smul_right (x y : Fin 3 → ℝ) (t : ℝ) :
    c13_dot3 x (fun i => t * y i) = t * c13_dot3 x y := by
  simp only [c13_dot3]; ring

lemma c15_dot3_add_left (x y z : Fin 3 → ℝ) :
    c13_dot3 (fun i => x i + y i) z = c13_dot3 x z + c13_dot3 y z := by
  simp only [c13_dot3]; ring

lemma c15_dot3_smul_left (x y : Fin 3 → ℝ) (t : ℝ) :
    c13_dot3 (fun i => t * x i) y = t * c13_dot3 x y := by
  simp only [c13_dot3]; ring

lemma c15_det3_rev (x y z : Fin 3 → ℝ) : c15_det3 z y x = -c15_det3 x y z := by
  simp only [c15_det3]; ring

lemma c15_det3_cyc (x y z : Fin 3 → ℝ) : c15_det3 y z x = c15_det3 x y z := by
  simp only [c15_det3]; ring

lemma c15_det3_sq (x y z : Fin 3 → ℝ) :
    c15_det3 x y z * c15_det3 x y z =
    c13_normSq3 x * c13_normSq3 y * c13_normSq3 z +
    2 * c13_dot3 x y * c13_dot3 x z * c13_dot3 y z -
    c13_normSq3 x * (c13_dot3 y z) ^ 2 -
    c13_normSq3 y * (c13_dot3 x z) ^ 2 -
    c13_normSq3 z * (c13_dot3 x y) ^ 2 := by
  simp only [c15_det3, c13_normSq3, c13_dot3]; ring

lemma c15_trace_blochMat (u : Fin 3 → ℝ) :
    Matrix.trace (c13_blochMat u) = ((2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.isValue,
    c15_blochMat_apply00, c15_blochMat_apply11]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    ring

lemma c15_trace_blochMat_mul3 (x y z : Fin 3 → ℝ) :
    Matrix.trace (c13_blochMat x * c13_blochMat y * c13_blochMat z) =
    ((2 * (1 + c13_dot3 x y + c13_dot3 y z + c13_dot3 x z) : ℝ) : ℂ) +
    ((2 * c15_det3 x y z : ℝ) : ℂ) * Complex.I := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.isValue,
    c15_blochMat_apply00, c15_blochMat_apply01, c15_blochMat_apply10, c15_blochMat_apply11]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, c13_dot3, c15_det3] <;>
    ring

lemma c15_bloch_herm_bloch (x : Fin 3 → ℝ) (α : ℝ) (w : Fin 3 → ℝ) :
    c13_blochMat x * c15_hermMat α w * c13_blochMat x =
    c15_hermMat (α * (1 + c13_normSq3 x) + 2 * c13_dot3 x w)
      (fun i => 2 * (α + c13_dot3 x w) * x i + (1 - c13_normSq3 x) * w i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      c15_blochMat_apply00, c15_blochMat_apply01, c15_blochMat_apply10, c15_blochMat_apply11,
      c15_hermMat_apply00, c15_hermMat_apply01, c15_hermMat_apply10, c15_hermMat_apply11]
     apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, c13_normSq3, c13_dot3] <;>
      ring)

lemma c15_bloch_aba (x y : Fin 3 → ℝ) :
    c13_blochMat x * c13_blochMat y * c13_blochMat x =
    c15_hermMat (1 + c13_normSq3 x + 2 * c13_dot3 x y)
      (fun i => 2 * (1 + c13_dot3 x y) * x i + (1 - c13_normSq3 x) * y i) := by
  rw [← c15_hermMat_one y, c15_bloch_herm_bloch, one_mul]

lemma c15_herm_symProd_bloch (α : ℝ) (w x : Fin 3 → ℝ) :
    c15_hermMat α w * c13_blochMat x + c13_blochMat x * c15_hermMat α w =
    c15_hermMat (2 * (α + c13_dot3 x w)) (fun i => 2 * (α * x i + w i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue,
      c15_blochMat_apply00, c15_blochMat_apply01, c15_blochMat_apply10, c15_blochMat_apply11,
      c15_hermMat_apply00, c15_hermMat_apply01, c15_hermMat_apply10, c15_hermMat_apply11]
     apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, c13_dot3] <;>
      ring)

lemma c15_trace_herm_herm (α₁ : ℝ) (w₁ : Fin 3 → ℝ) (α₂ : ℝ) (w₂ : Fin 3 → ℝ) :
    Matrix.trace (c15_hermMat α₁ w₁ * c15_hermMat α₂ w₂) =
    ((2 * (α₁ * α₂ + c13_dot3 w₁ w₂) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.isValue,
    c15_hermMat_apply00, c15_hermMat_apply01, c15_hermMat_apply10, c15_hermMat_apply11]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, c13_dot3] <;>
    ring

lemma c15_trace_bloch_herm (x : Fin 3 → ℝ) (α : ℝ) (w : Fin 3 → ℝ) :
    Matrix.trace (c13_blochMat x * c15_hermMat α w) =
    ((2 * (α + c13_dot3 x w) : ℝ) : ℂ) := by
  rw [← c15_hermMat_one x, c15_trace_herm_herm, one_mul]

lemma c15_trace_herm_bloch (α : ℝ) (w x : Fin 3 → ℝ) :
    Matrix.trace (c15_hermMat α w * c13_blochMat x) =
    ((2 * (α + c13_dot3 w x) : ℝ) : ℂ) := by
  rw [← c15_hermMat_one x, c15_trace_herm_herm, mul_one]

lemma c15_trace_sq_Z01 (u₁ u₂ u₃ : Fin 3 → ℝ) :
    (Matrix.trace ((c15_kron (1 : Matrix (Fin 2) (Fin 2) ℂ) (c13_blochMat u₁).transpose *
      c15_ZMat ((2 * (1 + c13_dot3 u₂ u₃) : ℝ) : ℂ)
        (c13_blochMat u₃) (c13_blochMat u₂).transpose
        ((c13_blochMat u₃).transpose * (c13_blochMat u₂).transpose)
        (c13_blochMat u₃ * c13_blochMat u₂)) *
      (c15_kron (1 : Matrix (Fin 2) (Fin 2) ℂ) (c13_blochMat u₁).transpose *
      c15_ZMat ((2 * (1 + c13_dot3 u₂ u₃) : ℝ) : ℂ)
        (c13_blochMat u₃) (c13_blochMat u₂).transpose
        ((c13_blochMat u₃).transpose * (c13_blochMat u₂).transpose)
        (c13_blochMat u₃ * c13_blochMat u₂)))).re = c15_N01 u₁ u₂ u₃ := by
  rw [c15_trace_sq_kron_ZMat]
  dsimp only
  set H1 := c13_blochMat u₁
  set H2 := c13_blochMat u₂
  set H3 := c13_blochMat u₃
  set c0 : ℂ := ((2 * (1 + c13_dot3 u₂ u₃) : ℝ) : ℂ)
  have hU : (1 : Matrix (Fin 2) (Fin 2) ℂ) * H1.transpose.transpose = H1 := by
    rw [Matrix.one_mul, Matrix.transpose_transpose]
  have hCt : (H3.transpose * H2.transpose).transpose = H2 * H3 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  have hQt : (H1.transpose * H2.transpose).transpose = H2 * H1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [hU, hCt, hQt, Matrix.one_mul, Matrix.one_mul, Matrix.transpose_transpose]
  have h4 : Matrix.trace (H3 * (c0 • H1 + H3 * H2 * H1) * (H2 * H1)) =
      c0 * Matrix.trace (H3 * (H1 * H2 * H1)) +
      Matrix.trace ((H3 * H3) * ((H2 * H1 * H2) * H1)) := by
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.mul_assoc]
  have h5 : Matrix.trace (H2 * H3 * H3 * H1 * (H2 * H1)) =
      Matrix.trace ((H3 * H3) * (H1 * (H2 * H1 * H2))) := by
    calc Matrix.trace (H2 * H3 * H3 * H1 * (H2 * H1))
        = Matrix.trace (H2 * (H3 * H3 * H1 * H2 * H1)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (H3 * H3 * H1 * H2 * H1 * H2) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((H3 * H3) * (H1 * (H2 * H1 * H2))) := by simp only [Matrix.mul_assoc]
  have h45 : 2 * Matrix.trace (H3 * (c0 • H1 + H3 * H2 * H1) * (H2 * H1)) +
      2 * Matrix.trace (H2 * H3 * H3 * H1 * (H2 * H1)) =
      2 * (c0 * Matrix.trace (H3 * (H1 * H2 * H1))) +
      2 * Matrix.trace ((H3 * H3) * ((H2 * H1 * H2) * H1 + H1 * (H2 * H1 * H2))) := by
    rw [h4, h5, mul_add (H3 * H3), Matrix.trace_add]; ring
  have h2b : Matrix.trace (H2 * H3 * (H3 * H2 * H1)) =
      Matrix.trace (H2 * (H3 * H3) * H2 * H1) := by
    simp only [Matrix.mul_assoc]
  have h6a : Matrix.trace (H3 * H3) = ((2 * (1 + c13_normSq3 u₃) : ℝ) : ℂ) := by
    dsimp only [H3]
    rw [← c15_hermMat_one u₃, c15_trace_herm_herm, one_mul, c15_dot3_self]
  have h6b : Matrix.trace ((H1.transpose * H2.transpose) * (H1.transpose * H2.transpose)) =
      Matrix.trace ((H2 * H1 * H2) * H1) := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.trace_transpose]
    simp only [Matrix.mul_assoc]
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [add_assoc ((Matrix.trace (c0 • H1 + H3 * H2 * H1)) ^ 2 +
      2 * Matrix.trace H1 * Matrix.trace (H2 * H3 * (c0 • H1 + H3 * H2 * H1)) +
      (Matrix.trace (H2 * H3 * H1)) ^ 2),
    h45, h6a, h6b, mul_add (H2 * H3), Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, h2b]
  dsimp only [H1, H2, H3, c0]
  rw [c15_blochMat_sq u₃, c15_bloch_herm_bloch, c15_bloch_aba u₁ u₂, c15_bloch_aba u₂ u₁,
    c15_herm_symProd_bloch, c15_trace_blochMat,
    c15_trace_blochMat_mul3 u₃ u₂ u₁, c15_trace_blochMat_mul3 u₂ u₃ u₁,
    c15_trace_herm_bloch, c15_trace_herm_bloch,
    c15_trace_bloch_herm, c15_trace_herm_herm, h2]
  simp only [pow_two, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im,
    c15_dot3_add_right, c15_dot3_smul_right, c15_dot3_add_left, c15_dot3_smul_left,
    c15_dot3_self, c15_det3_rev u₁ u₂ u₃, c15_det3_cyc u₁ u₂ u₃]
  have hd := c15_det3_sq u₁ u₂ u₃
  simp only [c15_dot3_comm u₂ u₁, c15_dot3_comm u₃ u₁, c15_dot3_comm u₃ u₂, c15_N01]
  linear_combination -8 * hd

lemma c15_N12_eq_N01_swap (u₁ u₂ u₃ : Fin 3 → ℝ) :
    c15_N12 u₁ u₂ u₃ = c15_N01 u₃ u₂ u₁ := by
  simp only [c15_N12, c15_N01, c13_normSq3, c13_dot3]
  ring

lemma c15_trace_sq_Z12 (u₁ u₂ u₃ : Fin 3 → ℝ) :
    (Matrix.trace ((c15_kron (1 : Matrix (Fin 2) (Fin 2) ℂ) (c13_blochMat u₃).transpose *
      c15_ZMat ((2 * (1 + c13_dot3 u₁ u₂) : ℝ) : ℂ)
        (c13_blochMat u₁) (c13_blochMat u₂).transpose
        ((c13_blochMat u₁).transpose * (c13_blochMat u₂).transpose)
        (c13_blochMat u₁ * c13_blochMat u₂)) *
      (c15_kron (1 : Matrix (Fin 2) (Fin 2) ℂ) (c13_blochMat u₃).transpose *
      c15_ZMat ((2 * (1 + c13_dot3 u₁ u₂) : ℝ) : ℂ)
        (c13_blochMat u₁) (c13_blochMat u₂).transpose
        ((c13_blochMat u₁).transpose * (c13_blochMat u₂).transpose)
        (c13_blochMat u₁ * c13_blochMat u₂)))).re = c15_N12 u₁ u₂ u₃ := by
  rw [c15_N12_eq_N01_swap, c15_dot3_comm u₁ u₂]
  exact c15_trace_sq_Z01 u₃ u₂ u₁

def c15_D_poly (u₁ u₂ u₃ : Fin 3 → ℝ) : ℝ :=
  12 + 8 * c13_dot3 u₁ u₂ + 4 * c13_dot3 u₁ u₃ + 8 * c13_dot3 u₂ u₃

lemma c15_D_poly_eq_normSq (u₁ u₂ u₃ : Fin 3 → ℝ) :
    c15_D_poly u₁ u₂ u₃ =
    2 * c13_normSq3 (fun i => u₁ i + 2 * u₂ i + u₃ i) +
    2 * (1 - c13_normSq3 u₁) + 8 * (1 - c13_normSq3 u₂) + 2 * (1 - c13_normSq3 u₃) := by
  simp only [c15_D_poly, c13_normSq3, c13_dot3]
  ring

lemma c15_cauchy_schwarz_dot3 (x y : Fin 3 → ℝ) :
    (c13_dot3 x y) ^ 2 ≤ c13_normSq3 x * c13_normSq3 y := by
  have h : c13_normSq3 x * c13_normSq3 y - (c13_dot3 x y) ^ 2 =
      (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 0 * y 2 - x 2 * y 0) ^ 2 +
      (x 1 * y 2 - x 2 * y 1) ^ 2 := by
    simp only [c13_normSq3, c13_dot3]
    ring
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
    sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

lemma c15_gram_det_nonneg (u₁ u₂ u₃ : Fin 3 → ℝ) :
    0 ≤ c13_normSq3 u₁ * c13_normSq3 u₂ * c13_normSq3 u₃ +
      2 * c13_dot3 u₁ u₂ * c13_dot3 u₁ u₃ * c13_dot3 u₂ u₃ -
      c13_normSq3 u₁ * (c13_dot3 u₂ u₃) ^ 2 -
      c13_normSq3 u₂ * (c13_dot3 u₁ u₃) ^ 2 -
      c13_normSq3 u₃ * (c13_dot3 u₁ u₂) ^ 2 := by
  rw [← c15_det3_sq]
  exact mul_self_nonneg _

lemma c15_N1_factored (u₁ u₂ u₃ : Fin 3 → ℝ) :
    c15_N1 u₁ u₂ u₃ =
    4 * (c15_D_poly u₁ u₂ u₃) ^ 2 -
    64 * (1 - c13_normSq3 u₃) * (c13_dot3 u₁ u₂ + 1) ^ 2 -
    16 * (1 - c13_normSq3 u₂) * (c13_dot3 u₁ u₃ - 1) ^ 2 -
    64 * (1 - c13_normSq3 u₁) * (c13_dot3 u₂ u₃ + 1) ^ 2 -
    64 * (1 - c13_normSq3 u₁) * (1 - c13_normSq3 u₂) -
    16 * (1 - c13_normSq3 u₁) * (1 - c13_normSq3 u₃) -
    64 * (1 - c13_normSq3 u₂) * (1 - c13_normSq3 u₃) := by
  simp only [c15_N1, c15_N0, c15_N1_site, c15_N2_site, c15_N3_site, c15_D_poly]
  ring

lemma c15_N2_factored (u₁ u₂ u₃ : Fin 3 → ℝ) :
    c15_N2 u₁ u₂ u₃ =
    2 * (c15_D_poly u₁ u₂ u₃) ^ 2 -
    32 * (1 - c13_normSq3 u₃) * (c13_dot3 u₁ u₂ + 1) ^ 2 -
    16 * (1 - c13_normSq3 u₂) * (c13_dot3 u₁ u₃ - 1) ^ 2 -
    32 * (1 - c13_normSq3 u₁) * (c13_dot3 u₂ u₃ + 1) ^ 2 -
    32 * (1 - c13_normSq3 u₁) * (1 - c13_normSq3 u₂) -
    16 * (1 - c13_normSq3 u₁) * (1 - c13_normSq3 u₃) -
    32 * (1 - c13_normSq3 u₂) * (1 - c13_normSq3 u₃) +
    40 * (1 - c13_normSq3 u₁) * (1 - c13_normSq3 u₂) * (1 - c13_normSq3 u₃) := by
  simp only [c15_N2, c15_N01, c15_N12, c15_D_poly]
  ring

lemma c15_weighted_purity_num_factored (u₁ u₂ u₃ : Fin 3 → ℝ) :
    4225 * c15_N1 u₁ u₂ u₃ + 9940 * c15_N2 u₁ u₂ u₃ -
    19950 * (c15_D_poly u₁ u₂ u₃) ^ 2 =
    16830 * (c15_D_poly u₁ u₂ u₃) ^ 2 -
    588480 * ((1 - c13_normSq3 u₃) * (c13_dot3 u₁ u₂ + 1) ^ 2 +
      (1 - c13_normSq3 u₁) * (c13_dot3 u₂ u₃ + 1) ^ 2 +
      (1 - c13_normSq3 u₁) * (1 - c13_normSq3 u₂) +
      (1 - c13_normSq3 u₂) * (1 - c13_normSq3 u₃)) -
    226640 * ((1 - c13_normSq3 u₂) * (c13_dot3 u₁ u₃ - 1) ^ 2 +
      (1 - c13_normSq3 u₁) * (1 - c13_normSq3 u₃)) +
    397600 * (1 - c13_normSq3 u₁) * (1 - c13_normSq3 u₂) * (1 - c13_normSq3 u₃) := by
  rw [c15_N1_factored, c15_N2_factored]
  ring

lemma c16_D_poly_pos (u₁ u₂ u₃ : Fin 3 → ℝ)
    (h1 : c13_normSq3 u₁ < 1) (h2 : c13_normSq3 u₂ < 1) (h3 : c13_normSq3 u₃ < 1) :
    0 < c15_D_poly u₁ u₂ u₃ := by
  rw [c15_D_poly_eq_normSq]
  have hsq : 0 ≤ c13_normSq3 (fun i => u₁ i + 2 * u₂ i + u₃ i) := c13_normSq3_nonneg _
  linarith

lemma c16_D_poly_eq_c13_D (u₁ u₂ u₃ : Fin 3 → ℝ) :
    c15_D_poly u₁ u₂ u₃ = c13_D u₁ u₂ u₃ := by
  rw [c15_D_poly_eq_normSq, c13_D_eq_sum_sq]
  simp only [c13_normSq3, c13_dot3]
  ring

lemma c18_trace_sq_conj {α : Type*} [Fintype α] [DecidableEq α]
    (K M : Matrix α α ℂ) :
    Matrix.trace ((K * M * K.conjTranspose) * (K * M * K.conjTranspose)) =
      Matrix.trace ((K.conjTranspose * K * M) * (K.conjTranspose * K * M)) := by
  calc Matrix.trace ((K * M * K.conjTranspose) * (K * M * K.conjTranspose))
      = Matrix.trace ((K * M * K.conjTranspose * K * M) * K.conjTranspose) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (K.conjTranspose * (K * M * K.conjTranspose * K * M)) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((K.conjTranspose * K * M) * (K.conjTranspose * K * M)) := by
          simp only [Matrix.mul_assoc]

lemma c18_kron_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    c15_kron A₁ B₁ * c15_kron A₂ B₂ = c15_kron (A₁ * A₂) (B₁ * B₂) := by
  ext p q
  simp only [Matrix.mul_apply, c15_kron, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma c18_kron_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (c15_kron A B).conjTranspose = c15_kron A.conjTranspose B.conjTranspose := by
  ext p q
  simp only [Matrix.conjTranspose_apply, c15_kron, Matrix.of_apply, star_mul]
  ring

lemma c18_kron_one_ZMat_conj (B : Matrix (Fin 2) (Fin 2) ℂ)
    (c : ℂ) (A₁ B₁ C₁ D₁ : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin 2 × Fin 2) :
    (c15_kron (1 : Matrix (Fin 2) (Fin 2) ℂ) B * c15_ZMat c A₁ B₁ C₁ D₁ *
      (c15_kron (1 : Matrix (Fin 2) (Fin 2) ℂ) B).conjTranspose) p q =
      c * B p.2 p.1 * B.conjTranspose q.1 q.2 +
      B p.2 p.1 * (C₁ * B.conjTranspose) q.1 q.2 +
      (B * D₁.transpose) p.2 p.1 * B.conjTranspose q.1 q.2 +
      A₁ p.1 q.1 * (B * B₁ * B.conjTranspose) p.2 q.2 := by
  rw [c18_kron_conjTranspose, Matrix.conjTranspose_one]
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  have hp1 : p1 = 0 ∨ p1 = 1 := match p1 with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  have hq1 : q1 = 0 ∨ q1 = 1 := match q1 with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  have h01 : ((0 : Fin 2) = 1) = False := eq_false (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ((1 : Fin 2) = 0) = False := eq_false (by decide : (1 : Fin 2) ≠ 0)
  rcases hp1 with rfl | rfl <;> rcases hq1 with rfl | rfl <;>
    (simp only [Matrix.mul_apply, c15_kron, c15_ZMat, Matrix.of_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, h01, h10,
      ite_true, ite_false,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add];
     ring)

lemma c18_purity_ratio_of_num_nonneg (u₁ u₂ u₃ : Fin 3 → ℝ)
    (h1 : c13_normSq3 u₁ < 1) (h2 : c13_normSq3 u₂ < 1) (h3 : c13_normSq3 u₃ < 1)
    (hnum : 0 ≤ 4225 * c15_N1 u₁ u₂ u₃ + 9940 * c15_N2 u₁ u₂ u₃ -
      19950 * (c15_D_poly u₁ u₂ u₃) ^ 2) :
    (19950 : ℝ) ≤ 4225 * (c15_N1 u₁ u₂ u₃ / (c15_D_poly u₁ u₂ u₃) ^ 2) +
      9940 * (c15_N2 u₁ u₂ u₃ / (c15_D_poly u₁ u₂ u₃) ^ 2) := by
  have hD : 0 < c15_D_poly u₁ u₂ u₃ := c16_D_poly_pos u₁ u₂ u₃ h1 h2 h3
  have hD2 : 0 < (c15_D_poly u₁ u₂ u₃) ^ 2 := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ hD2]
  linarith

lemma c18_square_crofton_le_of_num_nonneg
    (u₁ u₂ u₃ : Fin 3 → ℝ)
    (h1 : c13_normSq3 u₁ < 1) (h2 : c13_normSq3 u₂ < 1) (h3 : c13_normSq3 u₃ < 1)
    (hnum : 0 ≤ 4225 * c15_N1 u₁ u₂ u₃ + 9940 * c15_N2 u₁ u₂ u₃ -
      19950 * (c15_D_poly u₁ u₂ u₃) ^ 2)
    (p0 p1 p2 p3 : Fin 2 → ℝ) (q01 q12 : Fin 4 → ℝ)
    (hp0 : ∀ i, 0 ≤ p0 i) (hs0 : ∑ i, p0 i = 1)
    (hp1 : ∀ i, 0 ≤ p1 i) (hs1 : ∑ i, p1 i = 1)
    (hp2 : ∀ i, 0 ≤ p2 i) (hs2 : ∑ i, p2 i = 1)
    (hp3 : ∀ i, 0 ≤ p3 i) (hs3 : ∑ i, p3 i = 1)
    (hq01 : ∀ i, 0 ≤ q01 i) (hs01 : ∑ i, q01 i = 1)
    (hq12 : ∀ i, 0 ≤ q12 i) (hs12 : ∑ i, q12 i = 1)
    (hP1 : (∑ i, (p0 i) ^ 2) + (∑ i, (p1 i) ^ 2) + (∑ i, (p2 i) ^ 2) + (∑ i, (p3 i) ^ 2) =
      c15_N1 u₁ u₂ u₃ / (c15_D_poly u₁ u₂ u₃) ^ 2)
    (hP2 : (∑ i, (q01 i) ^ 2) + (∑ i, (q12 i) ^ 2) =
      c15_N2 u₁ u₂ u₃ / (c15_D_poly u₁ u₂ u₃) ^ 2) :
    (1 - Real.sqrt 2 / 2) *
      ((-∑ i, p0 i * Real.log (p0 i) / Real.log 2) +
       (-∑ i, p1 i * Real.log (p1 i) / Real.log 2) +
       (-∑ i, p2 i * Real.log (p2 i) / Real.log 2) +
       (-∑ i, p3 i * Real.log (p3 i) / Real.log 2)) +
    (Real.sqrt 2 - 1) *
      ((-∑ i, q01 i * Real.log (q01 i) / Real.log 2) +
       (-∑ i, q12 i * Real.log (q12 i) / Real.log 2)) ≤ (221 : ℝ) / 100 := by
  have hP1_nn : 0 ≤ (∑ i, (p0 i) ^ 2) + (∑ i, (p1 i) ^ 2) +
      (∑ i, (p2 i) ^ 2) + (∑ i, (p3 i) ^ 2) :=
    add_nonneg (add_nonneg (add_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hP2_nn : 0 ≤ (∑ i, (q01 i) ^ 2) + (∑ i, (q12 i) ^ 2) :=
    add_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hQ : (1995 : ℝ) / 1000 ≤
      (1 / Real.log 2) * (1 - Real.sqrt 2 / 2) *
        ((∑ i, (p0 i) ^ 2) + (∑ i, (p1 i) ^ 2) + (∑ i, (p2 i) ^ 2) + (∑ i, (p3 i) ^ 2)) +
      (12 / 5) * (Real.sqrt 2 - 1) * ((∑ i, (q01 i) ^ 2) + (∑ i, (q12 i) ^ 2)) := by
    apply c8_purity_ineq_of_rational _ _ hP1_nn hP2_nn
    rw [hP1, hP2]
    exact c18_purity_ratio_of_num_nonneg u₁ u₂ u₃ h1 h2 h3 hnum
  exact c7_square_crofton_le_of_purity_lower p0 p1 p2 p3 q01 q12
    hp0 hs0 hp1 hs1 hp2 hs2 hp3 hs3 hq01 hs01 hq12 hs12 hQ

lemma c19_reducedDensityMatrix_pos_smul {n : ℕ} {dim : Fin n → ℕ}
    (r : ℝ) (hr : 0 < r) (T : Tensor n dim) (L : Finset (Fin n)) :
    reducedDensityMatrix (fun idx => (r : ℂ) * T idx) L = reducedDensityMatrix T L := by
  unfold reducedDensityMatrix
  rw [c2_normalizeTensor_pos_smul r hr T]

lemma c19_isHermitian_eigenvalues_congr {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues = hB.eigenvalues := by
  subst h
  rfl

lemma c19_cutEntropy_pos_smul {n : ℕ} {dim : Fin n → ℕ}
    (r : ℝ) (hr : 0 < r) (T : Tensor n dim) (L : Finset (Fin n)) :
    cutEntropy (fun idx => (r : ℂ) * T idx) L = cutEntropy T L := by
  unfold cutEntropy
  have h := c19_isHermitian_eigenvalues_congr
    (reducedDensityMatrix_isHermitian (fun idx => (r : ℂ) * T idx) L)
    (reducedDensityMatrix_isHermitian T L)
    (c19_reducedDensityMatrix_pos_smul r hr T L)
  rw [h]

lemma c19_squareCroftonEntropy_pos_smul {dim : Fin 4 → ℕ}
    (r : ℝ) (hr : 0 < r) (T : Tensor 4 dim) :
    squareCroftonEntropy (fun idx => (r : ℂ) * T idx) = squareCroftonEntropy T := by
  unfold squareCroftonEntropy
  simp only [c19_cutEntropy_pos_smul r hr T]

def c19_fin4_equiv_prod : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (1, 0)
    | 3 => (1, 1)
  invFun
    | (0, 0) => 0
    | (0, 1) => 1
    | (1, 0) => 2
    | (1, 1) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

lemma c19_sum_eig_equiv {k : ℕ} (T : Tensor 4 (fun _ => 2)) (hT : T ≠ 0) (L : Finset (Fin 4))
    (e : Fin k ≃ ((t : {t : Fin 4 // t ∈ L}) → Fin 2)) :
    ∑ i : Fin k, (reducedDensityMatrix_isHermitian T L).eigenvalues (e i) = 1 := by
  rw [Equiv.sum_comp e (fun x => (reducedDensityMatrix_isHermitian T L).eigenvalues x)]
  exact c3_reducedDensityMatrix_eigenvalues_sum T hT L

lemma c19_sum_eig_sq_equiv {k : ℕ} (T : Tensor 4 (fun _ => 2)) (L : Finset (Fin 4))
    (e : Fin k ≃ ((t : {t : Fin 4 // t ∈ L}) → Fin 2)) :
    ∑ i : Fin k, ((reducedDensityMatrix_isHermitian T L).eigenvalues (e i)) ^ 2 =
      (Matrix.trace (c14_unnormRDM T L * c14_unnormRDM T L)).re / (tensorNormSq T) ^ 2 := by
  rw [Equiv.sum_comp e (fun x => ((reducedDensityMatrix_isHermitian T L).eigenvalues x) ^ 2)]
  rw [← c10_hermitian_sq_trace_eq_sum_eigenvalues_sq (reducedDensityMatrix T L)
    (reducedDensityMatrix_isHermitian T L)]
  rw [sq]
  exact c14_rdm_purity_eq_unnorm T L

lemma c19_cutEntropy_eq_equiv {k : ℕ} (T : Tensor 4 (fun _ => 2)) (L : Finset (Fin 4))
    (e : Fin k ≃ ((t : {t : Fin 4 // t ∈ L}) → Fin 2)) :
    -∑ i : Fin k, (reducedDensityMatrix_isHermitian T L).eigenvalues (e i) *
      Real.log ((reducedDensityMatrix_isHermitian T L).eigenvalues (e i)) / Real.log 2 =
      cutEntropy T L := by
  unfold cutEntropy
  congr 1
  exact Equiv.sum_comp e (fun x =>
    (reducedDensityMatrix_isHermitian T L).eigenvalues x *
    Real.log ((reducedDensityMatrix_isHermitian T L).eigenvalues x) / Real.log 2)

lemma c19_squareCroftonEntropy_le_of_unnorm_purities
    (T : Tensor 4 (fun _ => 2)) (hT : T ≠ 0)
    (u₁ u₂ u₃ : Fin 3 → ℝ)
    (h1 : c13_normSq3 u₁ < 1) (h2 : c13_normSq3 u₂ < 1) (h3 : c13_normSq3 u₃ < 1)
    (hnum : 0 ≤ 4225 * c15_N1 u₁ u₂ u₃ + 9940 * c15_N2 u₁ u₂ u₃ -
      19950 * (c15_D_poly u₁ u₂ u₃) ^ 2)
    (hD : tensorNormSq T = c15_D_poly u₁ u₂ u₃)
    (hN1 :
      (Matrix.trace (c14_unnormRDM T {0} * c14_unnormRDM T {0})).re +
      (Matrix.trace (c14_unnormRDM T {1} * c14_unnormRDM T {1})).re +
      (Matrix.trace (c14_unnormRDM T {2} * c14_unnormRDM T {2})).re +
      (Matrix.trace (c14_unnormRDM T {3} * c14_unnormRDM T {3})).re =
      c15_N1 u₁ u₂ u₃)
    (hN2 :
      (Matrix.trace (c14_unnormRDM T ({0, 1} : Finset (Fin 4)) *
        c14_unnormRDM T ({0, 1} : Finset (Fin 4)))).re +
      (Matrix.trace (c14_unnormRDM T ({1, 2} : Finset (Fin 4)) *
        c14_unnormRDM T ({1, 2} : Finset (Fin 4)))).re =
      c15_N2 u₁ u₂ u₃) :
    squareCroftonEntropy T ≤ (221 : ℝ) / 100 := by
  let e0 := c14_equivSingleton 0
  let e1 := c14_equivSingleton 1
  let e2 := c14_equivSingleton 2
  let e3 := c14_equivSingleton 3
  let e01 := c19_fin4_equiv_prod.trans (c14_equivPair (i := (0 : Fin 4)) (j := 1) (by decide))
  let e12 := c19_fin4_equiv_prod.trans (c14_equivPair (i := (1 : Fin 4)) (j := 2) (by decide))
  let p0 : Fin 2 → ℝ := fun i => (reducedDensityMatrix_isHermitian T {0}).eigenvalues (e0 i)
  let p1 : Fin 2 → ℝ := fun i => (reducedDensityMatrix_isHermitian T {1}).eigenvalues (e1 i)
  let p2 : Fin 2 → ℝ := fun i => (reducedDensityMatrix_isHermitian T {2}).eigenvalues (e2 i)
  let p3 : Fin 2 → ℝ := fun i => (reducedDensityMatrix_isHermitian T {3}).eigenvalues (e3 i)
  let q01 : Fin 4 → ℝ :=
    fun i => (reducedDensityMatrix_isHermitian T ({0, 1} : Finset (Fin 4))).eigenvalues (e01 i)
  let q12 : Fin 4 → ℝ :=
    fun i => (reducedDensityMatrix_isHermitian T ({1, 2} : Finset (Fin 4))).eigenvalues (e12 i)
  have hP1 : (∑ i, (p0 i) ^ 2) + (∑ i, (p1 i) ^ 2) + (∑ i, (p2 i) ^ 2) + (∑ i, (p3 i) ^ 2) =
      c15_N1 u₁ u₂ u₃ / (c15_D_poly u₁ u₂ u₃) ^ 2 := by
    simp only [p0, p1, p2, p3, c19_sum_eig_sq_equiv, hD]
    rw [← add_div, ← add_div, ← add_div, hN1]
  have hP2 : (∑ i, (q01 i) ^ 2) + (∑ i, (q12 i) ^ 2) =
      c15_N2 u₁ u₂ u₃ / (c15_D_poly u₁ u₂ u₃) ^ 2 := by
    simp only [q01, q12, c19_sum_eig_sq_equiv, hD]
    rw [← add_div, hN2]
  have hmain := c18_square_crofton_le_of_num_nonneg u₁ u₂ u₃ h1 h2 h3 hnum
    p0 p1 p2 p3 q01 q12
    (fun i => c3_reducedDensityMatrix_eigenvalues_nonneg T {0} (e0 i))
    (c19_sum_eig_equiv T hT {0} e0)
    (fun i => c3_reducedDensityMatrix_eigenvalues_nonneg T {1} (e1 i))
    (c19_sum_eig_equiv T hT {1} e1)
    (fun i => c3_reducedDensityMatrix_eigenvalues_nonneg T {2} (e2 i))
    (c19_sum_eig_equiv T hT {2} e2)
    (fun i => c3_reducedDensityMatrix_eigenvalues_nonneg T {3} (e3 i))
    (c19_sum_eig_equiv T hT {3} e3)
    (fun i => c3_reducedDensityMatrix_eigenvalues_nonneg T ({0, 1} : Finset (Fin 4)) (e01 i))
    (c19_sum_eig_equiv T hT ({0, 1} : Finset (Fin 4)) e01)
    (fun i => c3_reducedDensityMatrix_eigenvalues_nonneg T ({1, 2} : Finset (Fin 4)) (e12 i))
    (c19_sum_eig_equiv T hT ({1, 2} : Finset (Fin 4)) e12)
    hP1 hP2
  unfold squareCroftonEntropy
  rw [← c19_cutEntropy_eq_equiv T {0} e0,
      ← c19_cutEntropy_eq_equiv T {1} e1,
      ← c19_cutEntropy_eq_equiv T {2} e2,
      ← c19_cutEntropy_eq_equiv T {3} e3,
      ← c19_cutEntropy_eq_equiv T ({0, 1} : Finset (Fin 4)) e01,
      ← c19_cutEntropy_eq_equiv T ({1, 2} : Finset (Fin 4)) e12]
  exact hmain

lemma c19_bmix_tensorNormSq_eq_D_poly (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (u₁ u₂ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    tensorNormSq (localFilterAct B Bmix) = c15_D_poly u₁ u₂ u₃ := by
  rw [c14_bmix_tensorNormSq_eq_D B u₁ u₂ u₃ hB0 hB1 hB2 hB3, ← c16_D_poly_eq_c13_D]

lemma c19_bmix_localFilterAct_ne_zero (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (u₁ u₂ u₃ : Fin 3 → ℝ)
    (h1 : c13_normSq3 u₁ < 1) (h2 : c13_normSq3 u₂ < 1) (h3 : c13_normSq3 u₃ < 1)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    localFilterAct B Bmix ≠ 0 := by
  intro hzero
  have hpos : 0 < tensorNormSq (localFilterAct B Bmix) := by
    rw [c19_bmix_tensorNormSq_eq_D_poly B u₁ u₂ u₃ hB0 hB1 hB2 hB3]
    exact c16_D_poly_pos u₁ u₂ u₃ h1 h2 h3
  have hEq0 : tensorNormSq (localFilterAct B Bmix) = 0 := by
    rw [c14_tensorNormSq_eq_sum_star_re, hzero]
    simp only [Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, Complex.zero_re]
  linarith

lemma c19_bmix_single_copy_upper_of_bloch
    (h_bloch : ∀ (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ),
      c13_normSq3 u₁ < 1 → c13_normSq3 u₂ < 1 → c13_normSq3 u₃ < 1 →
      B 0 = 1 →
      (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose →
      (B 2).conjTranspose * B 2 = c13_blochMat u₂ →
      (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose →
      squareCroftonEntropy (localFilterAct B Bmix) ≤ (221 : ℝ) / 100) :
    squareCroftonSup Bmix ≤ (221 : ℝ) / 100 := by
  apply c13_bmix_price_le_of_invertible
  intro A hA
  obtain ⟨B, u₁, u₂, u₃, c, hc, h1, h2, h3, hB0, hB1, hB2, hB3, hBA⟩ :=
    c13_bmix_filter_reduce_bloch A hA
  have hBA_fun : localFilterAct B Bmix =
      fun idx => (c : ℂ) * localFilterAct A Bmix idx := funext hBA
  have hEq : squareCroftonEntropy (localFilterAct B Bmix) =
      squareCroftonEntropy (localFilterAct A Bmix) := by
    rw [hBA_fun]
    exact c19_squareCroftonEntropy_pos_smul c hc (localFilterAct A Bmix)
  rw [← hEq]
  exact h_bloch B u₁ u₂ u₃ h1 h2 h3 hB0 hB1 hB2 hB3

lemma c19_bmix_single_copy_upper_of_num_and_traces
    (hnum : ∀ (u₁ u₂ u₃ : Fin 3 → ℝ),
      c13_normSq3 u₁ < 1 → c13_normSq3 u₂ < 1 → c13_normSq3 u₃ < 1 →
      0 ≤ 4225 * c15_N1 u₁ u₂ u₃ + 9940 * c15_N2 u₁ u₂ u₃ -
        19950 * (c15_D_poly u₁ u₂ u₃) ^ 2)
    (hN1 : ∀ (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ),
      B 0 = 1 →
      (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose →
      (B 2).conjTranspose * B 2 = c13_blochMat u₂ →
      (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose →
      (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) {0} *
        c14_unnormRDM (localFilterAct B Bmix) {0})).re +
      (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) {1} *
        c14_unnormRDM (localFilterAct B Bmix) {1})).re +
      (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) {2} *
        c14_unnormRDM (localFilterAct B Bmix) {2})).re +
      (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) {3} *
        c14_unnormRDM (localFilterAct B Bmix) {3})).re =
      c15_N1 u₁ u₂ u₃)
    (hN2 : ∀ (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ),
      B 0 = 1 →
      (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose →
      (B 2).conjTranspose * B 2 = c13_blochMat u₂ →
      (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose →
      (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) ({0, 1} : Finset (Fin 4)) *
        c14_unnormRDM (localFilterAct B Bmix) ({0, 1} : Finset (Fin 4)))).re +
      (Matrix.trace (c14_unnormRDM (localFilterAct B Bmix) ({1, 2} : Finset (Fin 4)) *
        c14_unnormRDM (localFilterAct B Bmix) ({1, 2} : Finset (Fin 4)))).re =
      c15_N2 u₁ u₂ u₃) :
    squareCroftonSup Bmix ≤ (221 : ℝ) / 100 := by
  apply c19_bmix_single_copy_upper_of_bloch
  intro B u₁ u₂ u₃ h1 h2 h3 hB0 hB1 hB2 hB3
  exact c19_squareCroftonEntropy_le_of_unnorm_purities
    (localFilterAct B Bmix)
    (c19_bmix_localFilterAct_ne_zero B u₁ u₂ u₃ h1 h2 h3 hB0 hB1 hB2 hB3)
    u₁ u₂ u₃ h1 h2 h3
    (hnum u₁ u₂ u₃ h1 h2 h3)
    (c19_bmix_tensorNormSq_eq_D_poly B u₁ u₂ u₃ hB0 hB1 hB2 hB3)
    (hN1 B u₁ u₂ u₃ hB0 hB1 hB2 hB3)
    (hN2 B u₁ u₂ u₃ hB0 hB1 hB2 hB3)

lemma c19_trace_sq_submatrix {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (M : Matrix α α ℂ) :
    Matrix.trace (M.submatrix e e * M.submatrix e e) = Matrix.trace (M * M) := by
  change ∑ i : β, ∑ j : β, M (e i) (e j) * M (e j) (e i) =
    ∑ i : α, ∑ j : α, M i j * M j i
  rw [Equiv.sum_comp e (fun a => ∑ j : β, M a (e j) * M (e j) a)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact Equiv.sum_comp e (fun b => M a b * M b a)

lemma c19_trace_sq_eq_of_submatrix {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (M : Matrix α α ℂ) (N : Matrix β β ℂ)
    (h : M.submatrix e e = N) :
    (Matrix.trace (M * M)).re = (Matrix.trace (N * N)).re := by
  rw [← h, c19_trace_sq_submatrix e M]

lemma c19_trace_sq_conj_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (M : Matrix α α ℂ) (P X Q : Matrix β β ℂ)
    (h : M.submatrix e e = P * X * Q) :
    (Matrix.trace (M * M)).re =
      (Matrix.trace ((Q * P * X) * (Q * P * X))).re := by
  rw [c19_trace_sq_eq_of_submatrix e M (P * X * Q) h]
  congr 1
  have h1 : (P * X * Q) * (P * X * Q) = (P * X) * (Q * P * X * Q) := by
    simp only [Matrix.mul_assoc]
  have h2 : (Q * P * X * Q) * (P * X) = (Q * P * X) * (Q * P * X) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, h2]

lemma c19_trace_sq_conj_mul_eq {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (M : Matrix α α ℂ) (P X Q H : Matrix β β ℂ)
    (h : M.submatrix e e = P * X * Q)
    (hH : Q * P = H) :
    (Matrix.trace (M * M)).re =
      (Matrix.trace ((H * X) * (H * X))).re := by
  rw [c19_trace_sq_conj_mul e M P X Q h, hH]

lemma c19_trace_sq_transpose {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    Matrix.trace (M.transpose * M.transpose) = Matrix.trace (M * M) := by
  change ∑ i : α, ∑ j : α, M j i * M i j = ∑ i : α, ∑ j : α, M i j * M j i
  rw [Finset.sum_comm]

lemma c19_trace_sq_re_transpose {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    (Matrix.trace (M.transpose * M.transpose)).re = (Matrix.trace (M * M)).re := by
  rw [c19_trace_sq_transpose]

def c19_prod_equiv_pair (a b : Fin 4) (hab : a ≠ b) :
    Fin 2 × Fin 2 ≃ ((t : {t : Fin 4 // t ∈ ({a, b} : Finset (Fin 4))}) → Fin 2) where
  toFun p := fun t => if t.1 = a then p.1 else p.2
  invFun f :=
    (f ⟨a, Finset.mem_insert_self a {b}⟩,
     f ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    exact Prod.ext (if_pos rfl) (if_neg hab.symm)
  right_inv f := by
    funext ⟨t, ht⟩
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact if_pos rfl
    · rcases Finset.mem_singleton.mp ht' with rfl
      exact if_neg hab.symm

def c20_mk4 (a b c d : Fin 2) : Fin 4 → Fin 2
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

lemma c20_mk4_0 (a b c d : Fin 2) : c20_mk4 a b c d 0 = a := rfl

lemma c20_mk4_1 (a b c d : Fin 2) : c20_mk4 a b c d 1 = b := rfl

lemma c20_mk4_2 (a b c d : Fin 2) : c20_mk4 a b c d 2 = c := rfl

lemma c20_mk4_3 (a b c d : Fin 2) : c20_mk4 a b c d 3 = d := rfl

def c20_equiv_fin4_fun : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) where
  toFun p := c20_mk4 p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun f := (f 0, f 1, f 2, f 3)
  left_inv p := by rcases p with ⟨_, _, _, _⟩; rfl
  right_inv f := by
    funext s
    fin_cases s <;> rfl

def c20_bmixT (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (i₀ i₁ i₂ i₃ : Fin 2) : ℂ :=
  B 1 i₁ i₀ * (∑ k : Fin 2, B 2 i₂ k * B 3 i₃ k) +
  (∑ k : Fin 2, B 1 i₁ k * B 2 i₂ k) * B 3 i₃ i₀

lemma c20_bmix_filter_apply (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hB0 : B 0 = 1)
    (idx : Fin 4 → Fin 2) :
    localFilterAct B Bmix idx =
    c20_bmixT B (idx 0) (idx 1) (idx 2) (idx 3) := by
  unfold localFilterAct Bmix c20_bmixT
  rw [← Equiv.sum_comp c20_equiv_fin4_fun]
  simp only [c20_equiv_fin4_fun, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.prod_univ_four,
    c20_mk4_0, c20_mk4_1, c20_mk4_2, c20_mk4_3, hB0, Matrix.one_apply, Fin.sum_univ_two]
  have h0 : idx 0 = 0 ∨ idx 0 = 1 := by
    rcases idx 0 with ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases h0 with h0 | h0 <;>
    simp only [h0, h01, h10, and_true, and_false,
      ite_true, ite_false, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add] <;> ring

lemma c20_bmix_filter_mk4 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hB0 : B 0 = 1)
    (i₀ i₁ i₂ i₃ : Fin 2) :
    localFilterAct B Bmix (c20_mk4 i₀ i₁ i₂ i₃) = c20_bmixT B i₀ i₁ i₂ i₃ := by
  rw [c20_bmix_filter_apply B hB0]
  rfl

lemma c20_bmixT_mul_star (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (i₀ i₁ i₂ i₃ j₀ j₁ j₂ j₃ : Fin 2) :
    c20_bmixT B i₀ i₁ i₂ i₃ * star (c20_bmixT B j₀ j₁ j₂ j₃) =
    (∑ k : Fin 2, ∑ l : Fin 2,
      (B 1 i₁ i₀ * star (B 1 j₁ j₀)) * (B 2 i₂ k * star (B 2 j₂ l)) * (B 3 i₃ k * star (B 3 j₃ l))) +
    (∑ k : Fin 2, ∑ l : Fin 2,
      (B 1 i₁ i₀ * star (B 1 j₁ l)) * (B 2 i₂ k * star (B 2 j₂ l)) * (B 3 i₃ k * star (B 3 j₃ j₀))) +
    (∑ k : Fin 2, ∑ l : Fin 2,
      (B 1 i₁ k * star (B 1 j₁ j₀)) * (B 2 i₂ k * star (B 2 j₂ l)) * (B 3 i₃ i₀ * star (B 3 j₃ l))) +
    (∑ k : Fin 2, ∑ l : Fin 2,
      (B 1 i₁ k * star (B 1 j₁ l)) * (B 2 i₂ k * star (B 2 j₂ l)) * (B 3 i₃ i₀ * star (B 3 j₃ j₀))) := by
  simp only [c20_bmixT, Fin.sum_univ_two, star_add, star_mul]
  ring

lemma c20_sum_mul_star_of_conjTranspose_mul {M H : Matrix (Fin 2) (Fin 2) ℂ}
    (h : M.conjTranspose * M = H) (a b : Fin 2) :
    ∑ i : Fin 2, M i a * star (M i b) = H b a := by
  have hba := congr_fun (congr_fun h b) a
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hba
  rw [← hba]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma c20_hB1_sum {B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} {u₁ : Fin 3 → ℝ}
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose) (a b : Fin 2) :
    ∑ i : Fin 2, B 1 i a * star (B 1 i b) = c13_blochMat u₁ a b := by
  simpa only [Matrix.transpose_apply] using c20_sum_mul_star_of_conjTranspose_mul hB1 a b

lemma c20_hB2_sum {B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} {u₂ : Fin 3 → ℝ}
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂) (a b : Fin 2) :
    ∑ i : Fin 2, B 2 i a * star (B 2 i b) = c13_blochMat u₂ b a :=
  c20_sum_mul_star_of_conjTranspose_mul hB2 a b

lemma c20_hB3_sum {B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} {u₃ : Fin 3 → ℝ}
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) (a b : Fin 2) :
    ∑ i : Fin 2, B 3 i a * star (B 3 i b) = c13_blochMat u₃ a b := by
  simpa only [Matrix.transpose_apply] using c20_sum_mul_star_of_conjTranspose_mul hB3 a b

lemma c20_blochMat_11 (u : Fin 3 → ℝ) :
    c13_blochMat u 1 1 = 2 - c13_blochMat u 0 0 := by
  simp only [c13_blochMat, Matrix.of_apply]
  push_cast
  ring

lemma c20_sum_blochMat_mul (u v : Fin 3 → ℝ) :
    ∑ k : Fin 2, ∑ l : Fin 2, c13_blochMat u k l * c13_blochMat v l k =
    ((2 * (1 + c13_dot3 u v) : ℝ) : ℂ) := by
  simp only [Fin.sum_univ_two, c13_blochMat, Matrix.of_apply, c13_dot3]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma c20_sum3_kl (A B C : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ i₃ : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      A k l i₁ * B k l i₂ * C k l i₃) =
    ∑ k : Fin 2, ∑ l : Fin 2,
      (∑ i₁ : Fin 2, A k l i₁) * (∑ i₂ : Fin 2, B k l i₂) * (∑ i₃ : Fin 2, C k l i₃) := by
  simp only [Fin.sum_univ_two]; ring

lemma c20_sum2_kl_left (c : Fin 2 → Fin 2 → ℂ) (A B : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      c k l * A k l i₁ * B k l i₂) =
    ∑ k : Fin 2, ∑ l : Fin 2,
      c k l * (∑ i₁ : Fin 2, A k l i₁) * (∑ i₂ : Fin 2, B k l i₂) := by
  simp only [Fin.sum_univ_two]; ring

lemma c20_sum2_kl_mid (A B : Fin 2 → Fin 2 → Fin 2 → ℂ) (c : Fin 2 → Fin 2 → ℂ) :
    (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      A k l i₁ * c k l * B k l i₂) =
    ∑ k : Fin 2, ∑ l : Fin 2,
      (∑ i₁ : Fin 2, A k l i₁) * c k l * (∑ i₂ : Fin 2, B k l i₂) := by
  simp only [Fin.sum_univ_two]; ring

lemma c20_sum2_kl_right (A B : Fin 2 → Fin 2 → Fin 2 → ℂ) (c : Fin 2 → Fin 2 → ℂ) :
    (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      A k l i₁ * B k l i₂ * c k l) =
    ∑ k : Fin 2, ∑ l : Fin 2,
      (∑ i₁ : Fin 2, A k l i₁) * (∑ i₂ : Fin 2, B k l i₂) * c k l := by
  simp only [Fin.sum_univ_two]; ring

lemma c20_trace_sq_mul_comm {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) :
    Matrix.trace ((A * B) * (A * B)) = Matrix.trace ((B * A) ^ 2) := by
  rw [pow_two]
  have h1 : (A * B) * (A * B) = A * (B * A * B) := by simp only [Matrix.mul_assoc]
  have h2 : (B * A * B) * A = (B * A) * (B * A) := by simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, h2]

def c20_equiv_single (s : Fin 4) :
    Fin 2 ≃ ({t : Fin 4 // t ∈ ({s} : Finset (Fin 4))} → Fin 2) where
  toFun x := fun _ => x
  invFun f := f ⟨s, Finset.mem_singleton_self s⟩
  left_inv _ := rfl
  right_inv f := by
    funext ⟨t, ht⟩
    rcases Finset.mem_singleton.mp ht with rfl
    rfl

def c20_compl0 : (Fin 2 × Fin 2 × Fin 2) ≃ ({t : Fin 4 // t ∉ ({0} : Finset (Fin 4))} → Fin 2) where
  toFun p t := if t.1 = 1 then p.1 else if t.1 = 2 then p.2.1 else p.2.2
  invFun f := (f ⟨1, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩)
  left_inv p := by rcases p with ⟨_, _, _⟩; rfl
  right_inv f := by
    funext ⟨t, ht⟩
    fin_cases t
    · exact absurd (by decide) ht
    · rfl
    · rfl
    · rfl

def c20_compl1 : (Fin 2 × Fin 2 × Fin 2) ≃ ({t : Fin 4 // t ∉ ({1} : Finset (Fin 4))} → Fin 2) where
  toFun p t := if t.1 = 0 then p.1 else if t.1 = 2 then p.2.1 else p.2.2
  invFun f := (f ⟨0, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩)
  left_inv p := by rcases p with ⟨_, _, _⟩; rfl
  right_inv f := by
    funext ⟨t, ht⟩
    fin_cases t
    · rfl
    · exact absurd (by decide) ht
    · rfl
    · rfl

def c20_compl2 : (Fin 2 × Fin 2 × Fin 2) ≃ ({t : Fin 4 // t ∉ ({2} : Finset (Fin 4))} → Fin 2) where
  toFun p t := if t.1 = 0 then p.1 else if t.1 = 1 then p.2.1 else p.2.2
  invFun f := (f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨3, by decide⟩)
  left_inv p := by rcases p with ⟨_, _, _⟩; rfl
  right_inv f := by
    funext ⟨t, ht⟩
    fin_cases t
    · rfl
    · rfl
    · exact absurd (by decide) ht
    · rfl

def c20_compl3 : (Fin 2 × Fin 2 × Fin 2) ≃ ({t : Fin 4 // t ∉ ({3} : Finset (Fin 4))} → Fin 2) where
  toFun p t := if t.1 = 0 then p.1 else if t.1 = 1 then p.2.1 else p.2.2
  invFun f := (f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩)
  left_inv p := by rcases p with ⟨_, _, _⟩; rfl
  right_inv f := by
    funext ⟨t, ht⟩
    fin_cases t
    · rfl
    · rfl
    · rfl
    · exact absurd (by decide) ht

def c20_compl01 : (Fin 2 × Fin 2) ≃ ({t : Fin 4 // t ∉ ({0, 1} : Finset (Fin 4))} → Fin 2) where
  toFun p t := if t.1 = 2 then p.1 else p.2
  invFun f := (f ⟨2, by decide⟩, f ⟨3, by decide⟩)
  left_inv p := by rcases p with ⟨_, _⟩; rfl
  right_inv f := by
    funext ⟨t, ht⟩
    fin_cases t
    · exact absurd (by decide) ht
    · exact absurd (by decide) ht
    · rfl
    · rfl

def c20_compl03 : (Fin 2 × Fin 2) ≃ ({t : Fin 4 // t ∉ ({0, 3} : Finset (Fin 4))} → Fin 2) where
  toFun p t := if t.1 = 1 then p.1 else p.2
  invFun f := (f ⟨1, by decide⟩, f ⟨2, by decide⟩)
  left_inv p := by rcases p with ⟨_, _⟩; rfl
  right_inv f := by
    funext ⟨t, ht⟩
    fin_cases t
    · exact absurd (by decide) ht
    · rfl
    · rfl
    · exact absurd (by decide) ht

def c20_compl12 : (Fin 2 × Fin 2) ≃ ({t : Fin 4 // t ∉ ({1, 2} : Finset (Fin 4))} → Fin 2) where
  toFun p t := if t.1 = 0 then p.1 else p.2
  invFun f := (f ⟨0, by decide⟩, f ⟨3, by decide⟩)
  left_inv p := by rcases p with ⟨_, _⟩; rfl
  right_inv f := by
    funext ⟨t, ht⟩
    fin_cases t
    · rfl
    · exact absurd (by decide) ht
    · exact absurd (by decide) ht
    · rfl

lemma c20_combine_0 (a b c d : Fin 2) :
    combineIdx ({0} : Finset (Fin 4)) (c20_equiv_single 0 a) (c20_compl0 (b, c, d)) =
    c20_mk4 a b c d := by
  funext s; fin_cases s <;> simp [combineIdx, c20_equiv_single, c20_compl0, c20_mk4]

lemma c20_combine_1 (a b c d : Fin 2) :
    combineIdx ({1} : Finset (Fin 4)) (c20_equiv_single 1 b) (c20_compl1 (a, c, d)) =
    c20_mk4 a b c d := by
  funext s; fin_cases s <;> simp [combineIdx, c20_equiv_single, c20_compl1, c20_mk4]

lemma c20_combine_2 (a b c d : Fin 2) :
    combineIdx ({2} : Finset (Fin 4)) (c20_equiv_single 2 c) (c20_compl2 (a, b, d)) =
    c20_mk4 a b c d := by
  funext s; fin_cases s <;> simp [combineIdx, c20_equiv_single, c20_compl2, c20_mk4]

lemma c20_combine_3 (a b c d : Fin 2) :
    combineIdx ({3} : Finset (Fin 4)) (c20_equiv_single 3 d) (c20_compl3 (a, b, c)) =
    c20_mk4 a b c d := by
  funext s; fin_cases s <;> simp [combineIdx, c20_equiv_single, c20_compl3, c20_mk4]

lemma c20_combine_01 (a b c d : Fin 2) :
    combineIdx ({0, 1} : Finset (Fin 4)) (c19_prod_equiv_pair 0 1 (by decide) (a, b))
      (c20_compl01 (c, d)) = c20_mk4 a b c d := by
  funext s; fin_cases s <;> simp [combineIdx, c19_prod_equiv_pair, c20_compl01, c20_mk4]

lemma c20_combine_03 (a b c d : Fin 2) :
    combineIdx ({0, 3} : Finset (Fin 4)) (c19_prod_equiv_pair 0 3 (by decide) (a, d))
      (c20_compl03 (b, c)) = c20_mk4 a b c d := by
  funext s; fin_cases s <;> simp [combineIdx, c19_prod_equiv_pair, c20_compl03, c20_mk4]

lemma c20_combine_12 (a b c d : Fin 2) :
    combineIdx ({1, 2} : Finset (Fin 4)) (c19_prod_equiv_pair 1 2 (by decide) (b, c))
      (c20_compl12 (a, d)) = c20_mk4 a b c d := by
  funext s; fin_cases s <;> simp [combineIdx, c19_prod_equiv_pair, c20_compl12, c20_mk4]

lemma c20_submatrix_site0 (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ u₃ : Fin 3 → ℝ)
    (hB0 : B 0 = 1)
    (hB1 : (B 1).conjTranspose * B 1 = (c13_blochMat u₁).transpose)
    (hB2 : (B 2).conjTranspose * B 2 = c13_blochMat u₂)
    (hB3 : (B 3).conjTranspose * B 3 = (c13_blochMat u₃).transpose) :
    (c14_unnormRDM (localFilterAct B Bmix) {0}).submatrix
      (c20_equiv_single 0) (c20_equiv_single 0) = c15_W0 u₁ u₂ u₃ := by
  ext i₀ j₀
  simp only [Matrix.submatrix_apply, c14_unnormRDM]
  rw [← Equiv.sum_comp c20_compl0]
  simp only [Fintype.sum_prod_type, c20_combine_0, c20_bmix_filter_mk4 B hB0,
    c20_bmixT_mul_star, Finset.sum_add_distrib, c20_sum3_kl,
    c20_hB1_sum hB1, c20_hB2_sum hB2, c20_hB3_sum hB3]
  simp only [c15_W0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    ← c20_sum_blochMat_mul, Fin.sum_univ_two]
  ring

end QTE
