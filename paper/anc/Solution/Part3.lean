module

public import Solution.Part2

@[expose] public section

/-! # Internal Proof Engine — Part 3 of 4 -/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace QTE

lemma c42_sepPos1D_of_neg {N : ℕ} (f : Fin N → ℝ) (L : Finset (Fin N))
    (hL : ¬ (L.Nonempty ∧ Lᶜ.Nonempty)) :
    c42_sepPos1D f L = 0 := by
  unfold c42_sepPos1D
  split
  · contradiction
  · rfl

lemma c42_sepWidth1D_eq_sepPos_add_compl {N : ℕ} (f : Fin N → ℝ) (L : Finset (Fin N)) :
    sepWidth1D f L = c42_sepPos1D f L + c42_sepPos1D f Lᶜ := by
  by_cases h1 : L.Nonempty ∧ Lᶜ.Nonempty
  · have h2 : Lᶜ.Nonempty ∧ Lᶜᶜ.Nonempty := by
      rw [compl_compl]
      exact ⟨h1.2, h1.1⟩
    rw [c42_sepPos1D_of_pos f L h1, c42_sepPos1D_of_pos f Lᶜ h2]
    have hinf : Lᶜᶜ.inf' h2.2 f = L.inf' h1.1 f := by
      apply le_antisymm
      · apply Finset.le_inf'
        intro i hi
        exact Finset.inf'_le f (by rwa [compl_compl])
      · apply Finset.le_inf'
        intro i hi
        exact Finset.inf'_le f (by rwa [compl_compl] at hi)
    rw [hinf]
    unfold sepWidth1D
    split
    · rfl
    · contradiction
  · have h2 : ¬ (Lᶜ.Nonempty ∧ Lᶜᶜ.Nonempty) := by
      rw [compl_compl]
      exact fun h => h1 ⟨h.2, h.1⟩
    rw [c42_sepPos1D_of_neg f L h1, c42_sepPos1D_of_neg f Lᶜ h2, add_zero]
    unfold sepWidth1D
    split
    · contradiction
    · rfl

lemma c42_sepWidth1D_nonneg {N : ℕ} (f : Fin N → ℝ) (L : Finset (Fin N)) :
    0 ≤ sepWidth1D f L := by
  unfold sepWidth1D
  split_ifs
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · exact le_rfl

lemma c42_sepWidth1D_empty {N : ℕ} (f : Fin N → ℝ) :
    sepWidth1D f ∅ = 0 := by
  have h : ¬ ((∅ : Finset (Fin N)).Nonempty ∧ (∅ : Finset (Fin N))ᶜ.Nonempty) :=
    fun h => h.1.ne_empty rfl
  unfold sepWidth1D
  split
  · contradiction
  · rfl

lemma c42_sepWidth1D_univ {N : ℕ} (f : Fin N → ℝ) :
    sepWidth1D f Finset.univ = 0 := by
  have h : ¬ ((Finset.univ : Finset (Fin N)).Nonempty ∧ (Finset.univ : Finset (Fin N))ᶜ.Nonempty) :=
    fun h => h.2.ne_empty Finset.compl_univ
  unfold sepWidth1D
  split
  · contradiction
  · rfl

lemma c42_inf'_congr {α : Type*} {S : Finset α} (hS : S.Nonempty) {f g : α → ℝ}
    (hfg : ∀ i ∈ S, f i = g i) : S.inf' hS f = S.inf' hS g :=
  le_antisymm
    (Finset.le_inf' hS _ (fun i hi => by rw [← hfg i hi]; exact Finset.inf'_le f hi))
    (Finset.le_inf' hS _ (fun i hi => by rw [hfg i hi]; exact Finset.inf'_le g hi))

lemma c42_sum_sepPos1D_aux {N : ℕ} (hN : (Finset.univ : Finset (Fin N)).Nonempty) :
    ∀ k : ℕ, ∀ f : Fin N → ℝ, (Finset.univ.image f).card = k →
      ∑ L : Finset (Fin N), c42_sepPos1D f L =
        Finset.univ.sup' hN f - Finset.univ.inf' hN f := by
  intro k
  induction k with
  | zero =>
    intro f hcard
    exfalso
    exact (hN.image f).ne_empty (Finset.card_eq_zero.mp hcard)
  | succ k ih =>
    intro f hcard
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' hN f
    set m := Finset.univ.inf' hN f
    have hm_mem : m ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨i_min, Finset.mem_univ _, hi_min.symm⟩
    rcases eq_or_ne k 0 with rfl | hk
    · have hconst : ∀ i : Fin N, f i = m := by
        intro i
        have hi : f i ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ i)
        exact Finset.card_le_one.mp (le_of_eq hcard) (f i) hi m hm_mem
      have hsup : Finset.univ.sup' hN f = m := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ (fun i _ => le_of_eq (hconst i))
        · exact (le_of_eq hi_min).trans (Finset.le_sup' f (Finset.mem_univ i_min))
      rw [hsup, sub_self]
      apply Finset.sum_eq_zero
      intro L _
      unfold c42_sepPos1D
      split_ifs with hL
      · have h1 : Lᶜ.inf' hL.2 f = m := by
          apply le_antisymm
          · obtain ⟨j, hj⟩ := hL.2
            exact (Finset.inf'_le f hj).trans (le_of_eq (hconst j))
          · exact Finset.le_inf' _ _ (fun j _ => le_of_eq (hconst j).symm)
        have h2 : L.sup' hL.1 f = m := by
          apply le_antisymm
          · exact Finset.sup'_le _ _ (fun j _ => le_of_eq (hconst j))
          · obtain ⟨j, hj⟩ := hL.1
            exact (le_of_eq (hconst j).symm).trans (Finset.le_sup' f hj)
        rw [h1, h2, sub_self, max_self]
      · rfl
    · set L₀ : Finset (Fin N) := Finset.univ.filter (fun i => f i = m)
      have hL₀ : L₀.Nonempty := ⟨i_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_min.symm⟩⟩
      have hL₀c : L₀ᶜ.Nonempty := by
        have herase : ((Finset.univ.image f).erase m).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hm_mem, hcard]
          omega
        obtain ⟨y, hy⟩ := herase
        obtain ⟨hym, hy_img⟩ := Finset.mem_erase.mp hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy_img
        exact ⟨j, Finset.mem_compl.mpr (fun hj => hym (Finset.mem_filter.mp hj).2)⟩
      set m₁ := L₀ᶜ.inf' hL₀c f
      obtain ⟨j₁, hj₁_mem, hj₁_eq⟩ := Finset.exists_mem_eq_inf' hL₀c f
      have hm₁_eq : m₁ = f j₁ := hj₁_eq
      have hm_le : ∀ i : Fin N, m ≤ f i := fun i => Finset.inf'_le f (Finset.mem_univ i)
      have hm_lt : m < m₁ := by
        have hne : f j₁ ≠ m := fun h =>
          (Finset.mem_compl.mp hj₁_mem) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact lt_of_le_of_ne (by rw [hm₁_eq]; exact hm_le j₁) (by rw [hm₁_eq]; exact hne.symm)
      set g : Fin N → ℝ := fun i => max m₁ (f i)
      have hg_of_compl : ∀ i ∈ L₀ᶜ, g i = f i := fun i hi => max_eq_right (Finset.inf'_le f hi)
      have hg_of_L₀ : ∀ i ∈ L₀, g i = m₁ := by
        intro i hi
        have hfi : f i = m := (Finset.mem_filter.mp hi).2
        show max m₁ (f i) = m₁
        rw [hfi]
        exact max_eq_left (le_of_lt hm_lt)
      have himg : Finset.univ.image g = (Finset.univ.image f).erase m := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hi : i ∈ L₀
          · rw [hg_of_L₀ i hi]
            exact ⟨ne_of_gt hm_lt, ⟨j₁, hm₁_eq.symm⟩⟩
          · have hic : i ∈ L₀ᶜ := Finset.mem_compl.mpr hi
            rw [hg_of_compl i hic]
            exact ⟨fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), ⟨i, rfl⟩⟩
        · rintro ⟨hym, ⟨i, rfl⟩⟩
          exact ⟨i, hg_of_compl i (Finset.mem_compl.mpr (fun h => hym (Finset.mem_filter.mp h).2))⟩
      have hcard_g : (Finset.univ.image g).card = k := by
        rw [himg, Finset.card_erase_of_mem hm_mem, hcard]
        omega
      have hinf_g : Finset.univ.inf' hN g = m₁ := by
        apply le_antisymm
        · calc Finset.univ.inf' hN g ≤ g j₁ := Finset.inf'_le g (Finset.mem_univ j₁)
            _ = m₁ := by rw [hg_of_compl j₁ hj₁_mem, ← hm₁_eq]
        · exact Finset.le_inf' _ _ (fun i _ => le_max_left _ _)
      have hsup_g : Finset.univ.sup' hN g = Finset.univ.sup' hN f := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ (fun i _ => max_le
            (by rw [hm₁_eq]; exact Finset.le_sup' f (Finset.mem_univ j₁))
            (Finset.le_sup' f (Finset.mem_univ i)))
        · exact Finset.sup'_le _ _ (fun i _ => (le_max_right m₁ (f i)).trans (Finset.le_sup' g (Finset.mem_univ i)))
      have hfL₀ : c42_sepPos1D f L₀ = m₁ - m := by
        rw [c42_sepPos1D_of_pos f L₀ ⟨hL₀, hL₀c⟩]
        have hsupL₀ : L₀.sup' hL₀ f = m := by
          apply le_antisymm
          · exact Finset.sup'_le _ _ (fun i hi => le_of_eq (Finset.mem_filter.mp hi).2)
          · exact (le_of_eq hi_min).trans
              (Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_min.symm⟩))
        rw [hsupL₀]
        exact max_eq_right (sub_nonneg.mpr (le_of_lt hm_lt))
      have hgL₀ : c42_sepPos1D g L₀ = 0 := by
        rw [c42_sepPos1D_of_pos g L₀ ⟨hL₀, hL₀c⟩]
        have hsupL₀ : L₀.sup' hL₀ g = m₁ := by
          apply le_antisymm
          · exact Finset.sup'_le _ _ (fun i hi => le_of_eq (hg_of_L₀ i hi))
          · exact (le_of_eq (hg_of_L₀ i_min
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_min.symm⟩)).symm).trans
              (Finset.le_sup' g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_min.symm⟩))
        have hinfL₀c : L₀ᶜ.inf' hL₀c g = m₁ := c42_inf'_congr hL₀c hg_of_compl
        rw [hinfL₀c, hsupL₀, sub_self, max_self]
      have h_eq : ∀ L : Finset (Fin N), L ≠ L₀ → c42_sepPos1D f L = c42_sepPos1D g L := by
        intro L hne
        by_cases hL : L.Nonempty ∧ Lᶜ.Nonempty
        · rw [c42_sepPos1D_of_pos f L hL, c42_sepPos1D_of_pos g L hL]
          by_cases hsub : L₀ ⊆ L
          · have hsubc : ∀ i ∈ Lᶜ, i ∈ L₀ᶜ :=
              fun i hi => Finset.mem_compl.mpr (fun hi₀ => Finset.mem_compl.mp hi (hsub hi₀))
            have hinfc : Lᶜ.inf' hL.2 g = Lᶜ.inf' hL.2 f :=
              c42_inf'_congr hL.2 (fun i hi => hg_of_compl i (hsubc i hi))
            have hex : ∃ j ∈ L, j ∉ L₀ := by
              by_contra hall
              exact hne (Finset.Subset.antisymm (fun j hj => by_contra fun hj0 => hall ⟨j, hj, hj0⟩) hsub)
            obtain ⟨j, hjL, hjL₀⟩ := hex
            have hm₁_le : m₁ ≤ L.sup' hL.1 f :=
              (Finset.inf'_le f (Finset.mem_compl.mpr hjL₀)).trans (Finset.le_sup' f hjL)
            have hsupL : L.sup' hL.1 g = L.sup' hL.1 f := by
              apply le_antisymm
              · exact Finset.sup'_le _ _ (fun i hi => max_le hm₁_le (Finset.le_sup' f hi))
              · exact Finset.sup'_le _ _ (fun i hi => (le_max_right m₁ (f i)).trans (Finset.le_sup' g hi))
            rw [hinfc, hsupL]
          · obtain ⟨i₀, hi₀L₀, hi₀L⟩ := Finset.not_subset.mp hsub
            have hi₀c : i₀ ∈ Lᶜ := Finset.mem_compl.mpr hi₀L
            obtain ⟨a, haL⟩ := hL.1
            have hf0 : Lᶜ.inf' hL.2 f ≤ L.sup' hL.1 f :=
              (Finset.inf'_le f hi₀c).trans <| (le_of_eq (Finset.mem_filter.mp hi₀L₀).2).trans <|
                (hm_le a).trans (Finset.le_sup' f haL)
            have hg0 : Lᶜ.inf' hL.2 g ≤ L.sup' hL.1 g :=
              (Finset.inf'_le g hi₀c).trans <| (le_of_eq (hg_of_L₀ i₀ hi₀L₀)).trans <|
                (le_max_left _ _).trans (Finset.le_sup' g haL)
            rw [max_eq_left (sub_nonpos.mpr hf0), max_eq_left (sub_nonpos.mpr hg0)]
        · rw [c42_sepPos1D_of_neg f L hL, c42_sepPos1D_of_neg g L hL]
      have hsum : ∑ L : Finset (Fin N), c42_sepPos1D f L =
          (∑ L : Finset (Fin N), c42_sepPos1D g L) + (m₁ - m) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ L₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ L₀)]
        have hrest : ∑ L ∈ Finset.univ.erase L₀, c42_sepPos1D f L =
            ∑ L ∈ Finset.univ.erase L₀, c42_sepPos1D g L :=
          Finset.sum_congr rfl (fun L hL => h_eq L (Finset.ne_of_mem_erase hL))
        rw [hrest, hfL₀, hgL₀]
        ring
      rw [hsum, ih g hcard_g, hsup_g, hinf_g]
      ring

theorem c42_sum_sepWidth1D {N : ℕ} (hN : (Finset.univ : Finset (Fin N)).Nonempty)
    (f : Fin N → ℝ) :
    ∑ L : Finset (Fin N), sepWidth1D f L =
      2 * (Finset.univ.sup' hN f - Finset.univ.inf' hN f) := by
  have hsplit : ∑ L : Finset (Fin N), sepWidth1D f L =
      (∑ L : Finset (Fin N), c42_sepPos1D f L) +
        (∑ L : Finset (Fin N), c42_sepPos1D f Lᶜ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun L _ => c42_sepWidth1D_eq_sepPos_add_compl f L)
  let eCompl : Finset (Fin N) ≃ Finset (Fin N) :=
    { toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl }
  have hcompl : ∑ L : Finset (Fin N), c42_sepPos1D f Lᶜ =
      ∑ L : Finset (Fin N), c42_sepPos1D f L :=
    Fintype.sum_equiv eCompl _ _ (fun _ => rfl)
  rw [hsplit, hcompl, c42_sum_sepPos1D_aux hN _ f rfl]
  ring

lemma c42_croftonWeightRd_nonneg {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) (L : Finset (Fin N)) :
    0 ≤ croftonWeightRd x dirs μ L := by
  unfold croftonWeightRd
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun u hu => mul_nonneg (hμ u hu) (c42_sepWidth1D_nonneg _ _))

lemma c42_croftonWeightRd_empty {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) :
    croftonWeightRd x dirs μ ∅ = 0 := by
  unfold croftonWeightRd
  simp only [c42_sepWidth1D_empty, mul_zero, Finset.sum_const_zero]

lemma c42_croftonWeightRd_univ {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) :
    croftonWeightRd x dirs μ Finset.univ = 0 := by
  unfold croftonWeightRd
  simp only [c42_sepWidth1D_univ, mul_zero, Finset.sum_const_zero]

theorem c42_croftonWeightRd_total_perimeter {N d : ℕ}
    (hN : (Finset.univ : Finset (Fin N)).Nonempty)
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) :
    ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L =
      ∑ u ∈ dirs, μ u *
        (Finset.univ.sup' hN (fun i => ∑ r : Fin d, u r * x i r) -
          Finset.univ.inf' hN (fun i => ∑ r : Fin d, u r * x i r)) := by
  unfold croftonWeightRd
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∑ u ∈ dirs, ∑ L : Finset (Fin N),
      μ u * sepWidth1D (fun i => ∑ r : Fin d, u r * x i r) L =
      2 * ∑ u ∈ dirs, μ u *
        (Finset.univ.sup' hN (fun i => ∑ r : Fin d, u r * x i r) -
          Finset.univ.inf' hN (fun i => ∑ r : Fin d, u r * x i r)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.mul_sum, c42_sum_sepWidth1D hN]
    ring
  rw [hinner]
  ring

lemma c42_unitSquareDir_injective : Function.Injective unitSquareDir := by
  intro a b hab
  have h0 : unitSquareDir a 0 = unitSquareDir b 0 := congrFun hab 0
  have h1 : unitSquareDir a 1 = unitSquareDir b 1 := congrFun hab 1
  fin_cases a <;> fin_cases b <;>
    first | rfl | (exfalso; dsimp only [unitSquareDir] at h0 h1; linarith)

lemma c42_fin4_sup'_eq (hN : (Finset.univ : Finset (Fin 4)).Nonempty) (f : Fin 4 → ℝ) (v : ℝ)
    (hle : ∀ i : Fin 4, f i ≤ v) (hex : ∃ i : Fin 4, f i = v) :
    Finset.univ.sup' hN f = v := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => hle i)
  · obtain ⟨i, hi⟩ := hex
    exact (le_of_eq hi.symm).trans (Finset.le_sup' f (Finset.mem_univ i))

lemma c42_fin4_inf'_eq (hN : (Finset.univ : Finset (Fin 4)).Nonempty) (f : Fin 4 → ℝ) (v : ℝ)
    (hle : ∀ i : Fin 4, v ≤ f i) (hex : ∃ i : Fin 4, f i = v) :
    Finset.univ.inf' hN f = v := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hex
    exact (Finset.inf'_le f (Finset.mem_univ i)).trans (le_of_eq hi)
  · exact Finset.le_inf' _ _ (fun i _ => hle i)

theorem c42_croftonWeightRd_unitSquare_total_perimeter :
    ∑ L : Finset (Fin 4),
      croftonWeightRd unitSquarePts unitSquareDirs unitSquareMu L = 2 := by
  have hN : (Finset.univ : Finset (Fin 4)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  rw [c42_croftonWeightRd_total_perimeter hN]
  unfold unitSquareDirs
  let _ : DecidableEq (Fin 2 → ℝ) := Classical.decEq (Fin 2 → ℝ)
  rw [Finset.sum_image (fun a _ b _ h => c42_unitSquareDir_injective h)]
  rw [Fin.sum_univ_four]
  have hμ0 : unitSquareMu (unitSquareDir 0) = Real.sqrt 2 - 1 := by
    unfold unitSquareMu; dsimp only [unitSquareDir]; norm_num
  have hμ1 : unitSquareMu (unitSquareDir 1) = Real.sqrt 2 - 1 := by
    unfold unitSquareMu; dsimp only [unitSquareDir]; norm_num
  have hμ2 : unitSquareMu (unitSquareDir 2) = 1 - Real.sqrt 2 / 2 := by
    unfold unitSquareMu; dsimp only [unitSquareDir]; norm_num
  have hμ3 : unitSquareMu (unitSquareDir 3) = 1 - Real.sqrt 2 / 2 := by
    unfold unitSquareMu; dsimp only [unitSquareDir]; norm_num
  have hs0 : Finset.univ.sup' hN (fun i => ∑ r : Fin 2, unitSquareDir 0 r * unitSquarePts i r) = 1 :=
    c42_fin4_sup'_eq hN _ 1
      (fun i => by fin_cases i <;> simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts] <;> norm_num)
      ⟨1, by simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts]; norm_num⟩
  have hi0 : Finset.univ.inf' hN (fun i => ∑ r : Fin 2, unitSquareDir 0 r * unitSquarePts i r) = 0 :=
    c42_fin4_inf'_eq hN _ 0
      (fun i => by fin_cases i <;> simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts] <;> norm_num)
      ⟨0, by simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts]; norm_num⟩
  have hs1 : Finset.univ.sup' hN (fun i => ∑ r : Fin 2, unitSquareDir 1 r * unitSquarePts i r) = 1 :=
    c42_fin4_sup'_eq hN _ 1
      (fun i => by fin_cases i <;> simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts] <;> norm_num)
      ⟨2, by simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts]; norm_num⟩
  have hi1 : Finset.univ.inf' hN (fun i => ∑ r : Fin 2, unitSquareDir 1 r * unitSquarePts i r) = 0 :=
    c42_fin4_inf'_eq hN _ 0
      (fun i => by fin_cases i <;> simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts] <;> norm_num)
      ⟨0, by simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts]; norm_num⟩
  have hs2 : Finset.univ.sup' hN (fun i => ∑ r : Fin 2, unitSquareDir 2 r * unitSquarePts i r) = 2 :=
    c42_fin4_sup'_eq hN _ 2
      (fun i => by fin_cases i <;> simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts] <;> norm_num)
      ⟨2, by simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts]; norm_num⟩
  have hi2 : Finset.univ.inf' hN (fun i => ∑ r : Fin 2, unitSquareDir 2 r * unitSquarePts i r) = 0 :=
    c42_fin4_inf'_eq hN _ 0
      (fun i => by fin_cases i <;> simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts] <;> norm_num)
      ⟨0, by simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts]; norm_num⟩
  have hs3 : Finset.univ.sup' hN (fun i => ∑ r : Fin 2, unitSquareDir 3 r * unitSquarePts i r) = 1 :=
    c42_fin4_sup'_eq hN _ 1
      (fun i => by fin_cases i <;> simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts] <;> norm_num)
      ⟨1, by simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts]; norm_num⟩
  have hi3 : Finset.univ.inf' hN (fun i => ∑ r : Fin 2, unitSquareDir 3 r * unitSquarePts i r) = -1 :=
    c42_fin4_inf'_eq hN _ (-1)
      (fun i => by fin_cases i <;> simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts] <;> norm_num)
      ⟨3, by simp only [Fin.sum_univ_two, unitSquareDir, unitSquarePts]; norm_num⟩
  rw [hμ0, hμ1, hμ2, hμ3, hs0, hi0, hs1, hi1, hs2, hi2, hs3, hi3]
  ring

lemma c43_croftonEntropyRd_nonneg {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} (T : Tensor N dim) :
    0 ≤ croftonEntropyRd x dirs μ T := by
  unfold croftonEntropyRd
  exact Finset.sum_nonneg fun L _ =>
    mul_nonneg (c42_croftonWeightRd_nonneg x dirs μ hμ L) (c3_cutEntropy_nonneg T L)

lemma c43_croftonEntropyRd_tensorProd {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    {d₁ d₂ : Fin N → ℕ} {T : Tensor N d₁} {U : Tensor N d₂}
    (hT : T ≠ 0) (hU : U ≠ 0) :
    croftonEntropyRd x dirs μ (tensorProd T U) =
      croftonEntropyRd x dirs μ T + croftonEntropyRd x dirs μ U := by
  unfold croftonEntropyRd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [c5_cutEntropy_tensorProd hT hU L, mul_add]

lemma c43_croftonEntropyRd_le_dimBound {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} (T : Tensor N dim) :
    croftonEntropyRd x dirs μ T ≤
      ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
        (Real.log (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2) := by
  unfold croftonEntropyRd
  exact Finset.sum_le_sum fun L _ =>
    mul_le_mul_of_nonneg_left (c4_cutEntropy_le_log_card T L)
      (c42_croftonWeightRd_nonneg x dirs μ hμ L)

lemma c43_croftonPriceRd_nonempty {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    {dim : Fin N → ℕ} (T : Tensor N dim) :
    { r : ℝ | ∃ A : (s : Fin N) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ,
      (∀ s, IsUnit (A s)) ∧ r = croftonEntropyRd x dirs μ (localFilterAct A T) }.Nonempty :=
  ⟨croftonEntropyRd x dirs μ (localFilterAct (fun _ => 1) T), fun _ => 1,
    fun _ => isUnit_one, rfl⟩

lemma c43_croftonPriceRd_bddAbove {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} (T : Tensor N dim) :
    BddAbove { r : ℝ | ∃ A : (s : Fin N) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ,
      (∀ s, IsUnit (A s)) ∧ r = croftonEntropyRd x dirs μ (localFilterAct A T) } := by
  refine ⟨∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
    (Real.log (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2), ?_⟩
  rintro r ⟨A, _, rfl⟩
  exact c43_croftonEntropyRd_le_dimBound x dirs μ hμ (localFilterAct A T)

lemma c43_croftonPriceRd_nonneg {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} (T : Tensor N dim) :
    0 ≤ croftonSupRd x dirs μ T := by
  refine le_trans (c43_croftonEntropyRd_nonneg x dirs μ hμ (localFilterAct (fun _ => 1) T)) ?_
  exact le_csSup (c43_croftonPriceRd_bddAbove x dirs μ hμ T) ⟨fun _ => 1, fun _ => isUnit_one, rfl⟩

def c43_reindexTensor {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (e : ∀ s : Fin N, Fin (d₁ s) ≃ Fin (d₂ s)) (T : Tensor N d₁) : Tensor N d₂ :=
  fun idx => T (fun s => (e s).symm (idx s))

lemma c43_tensorNormSq_reindex {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (e : ∀ s : Fin N, Fin (d₁ s) ≃ Fin (d₂ s)) (T : Tensor N d₁) :
    tensorNormSq (c43_reindexTensor e T) = tensorNormSq T := by
  unfold tensorNormSq c43_reindexTensor
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun s => (e s).symm)) _ _ fun idx => ?_
  rfl

lemma c43_normalizeTensor_reindex {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (e : ∀ s : Fin N, Fin (d₁ s) ≃ Fin (d₂ s)) (T : Tensor N d₁)
    (idx : (s : Fin N) → Fin (d₂ s)) :
    normalizeTensor (c43_reindexTensor e T) idx =
      normalizeTensor T (fun s => (e s).symm (idx s)) := by
  unfold normalizeTensor
  rw [c43_tensorNormSq_reindex]
  rfl

lemma c43_reducedDensityMatrix_reindex {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (e : ∀ s : Fin N, Fin (d₁ s) ≃ Fin (d₂ s)) (T : Tensor N d₁) (L : Finset (Fin N))
    (i j : (s : L) → Fin (d₁ s.1)) :
    reducedDensityMatrix (c43_reindexTensor e T) L
      (Equiv.piCongrRight (fun s : L => e s.1) i)
      (Equiv.piCongrRight (fun s : L => e s.1) j) =
    reducedDensityMatrix T L i j := by
  unfold reducedDensityMatrix
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun s : {s : Fin N // s ∉ L} => (e s.1).symm))
    _ _ fun c => ?_
  rw [c43_normalizeTensor_reindex, c43_normalizeTensor_reindex]
  have hcomb : ∀ k : (s : L) → Fin (d₁ s.1),
      (fun s : Fin N => (e s).symm (combineIdx L (Equiv.piCongrRight (fun s : L => e s.1) k) c s)) =
      combineIdx L k (Equiv.piCongrRight (fun s : {s : Fin N // s ∉ L} => (e s.1).symm) c) := by
    intro k
    ext s
    unfold combineIdx
    split_ifs with hs
    · simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
    · simp only [Equiv.piCongrRight_apply, Pi.map_apply]
  rw [hcomb i, hcomb j]

lemma c43_cutEntropy_reindex {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (e : ∀ s : Fin N, Fin (d₁ s) ≃ Fin (d₂ s)) (T : Tensor N d₁) (L : Finset (Fin N)) :
    cutEntropy (c43_reindexTensor e T) L = cutEntropy T L := by
  rw [c4_cutEntropy_eq_rdm_entropy, c4_cutEntropy_eq_rdm_entropy]
  let eL : ((s : L) → Fin (d₁ s.1)) ≃ ((s : L) → Fin (d₂ s.1)) :=
    Equiv.piCongrRight (fun s : L => e s.1)
  exact c41_hermitian_entropy_embed eL.toEmbedding
    (reducedDensityMatrix T L) (reducedDensityMatrix (c43_reindexTensor e T) L)
    (reducedDensityMatrix_isHermitian T L)
    (reducedDensityMatrix_isHermitian (c43_reindexTensor e T) L)
    (fun i j => c43_reducedDensityMatrix_reindex e T L i j)
    (fun x _ hx => False.elim (hx (eL.symm x) (eL.apply_symm_apply x)))
    (fun _ y hy => False.elim (hy (eL.symm y) (eL.apply_symm_apply y)))

lemma c43_croftonEntropyRd_reindex {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    {d₁ d₂ : Fin N → ℕ} (e : ∀ s : Fin N, Fin (d₁ s) ≃ Fin (d₂ s)) (T : Tensor N d₁) :
    croftonEntropyRd x dirs μ (c43_reindexTensor e T) =
      croftonEntropyRd x dirs μ T := by
  unfold croftonEntropyRd
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [c43_cutEntropy_reindex]

lemma c43_localFilterAct_reindex {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (e : ∀ s : Fin N, Fin (d₁ s) ≃ Fin (d₂ s))
    (A : ∀ s : Fin N, Matrix (Fin (d₂ s)) (Fin (d₂ s)) ℂ) (T : Tensor N d₁) :
    localFilterAct A (c43_reindexTensor e T) =
      c43_reindexTensor e (localFilterAct (fun s => Matrix.reindex (e s).symm (e s).symm (A s)) T) := by
  ext idx
  simp only [localFilterAct, c43_reindexTensor, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun s => (e s).symm)) _ _ fun j => ?_
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.apply_symm_apply]

lemma c43_isUnit_reindex {m n : ℕ} (e : Fin m ≃ Fin n)
    (M : Matrix (Fin m) (Fin m) ℂ) (hM : IsUnit M) :
    IsUnit (Matrix.reindex e e M) := by
  have hmul : ∀ A B : Matrix (Fin m) (Fin m) ℂ,
      Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
    intro A B
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    refine Fintype.sum_equiv e.symm _ _ fun _ => rfl
  have hone : Matrix.reindex e e (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      e.symm.injective.eq_iff]
  rcases hM with ⟨u, rfl⟩
  refine ⟨⟨Matrix.reindex e e u.val, Matrix.reindex e e u.inv, ?_, ?_⟩, rfl⟩
  · rw [hmul, u.val_inv, hone]
  · rw [hmul, u.inv_val, hone]

lemma c43_croftonPriceRd_reindex {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    {d₁ d₂ : Fin N → ℕ} (e : ∀ s : Fin N, Fin (d₁ s) ≃ Fin (d₂ s)) (T : Tensor N d₁) :
    croftonSupRd x dirs μ (c43_reindexTensor e T) =
      croftonSupRd x dirs μ T := by
  unfold croftonSupRd
  congr 1
  ext r
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨fun s => Matrix.reindex (e s).symm (e s).symm (A s),
      fun s => c43_isUnit_reindex (e s).symm (A s) (hA s), ?_⟩
    rw [c43_localFilterAct_reindex, c43_croftonEntropyRd_reindex]
  · rintro ⟨A, hA, rfl⟩
    refine ⟨fun s => Matrix.reindex (e s) (e s) (A s),
      fun s => c43_isUnit_reindex (e s) (A s) (hA s), ?_⟩
    rw [c43_localFilterAct_reindex, c43_croftonEntropyRd_reindex]
    congr 2
    ext s i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]

lemma c43_fekete_mul (a : ℕ → ℝ)
    (h_super : ∀ m k, 1 ≤ m → 1 ≤ k → a m + a k ≤ a (m + k))
    (m : ℕ) (hm : 1 ≤ m) :
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) * a m ≤ a (q * m)
  | 0, hq => by omega
  | 1, _ => by simp only [Nat.cast_one, one_mul, le_refl]
  | q + 2, _ => by
    have ih := c43_fekete_mul a h_super m hm (q + 1) (by omega)
    have hmul : 1 ≤ (q + 1) * m := Nat.mul_pos (by omega) hm
    have hstep := h_super ((q + 1) * m) m hmul hm
    have heq : (q + 2) * m = (q + 1) * m + m := by ring
    have hcast : ((q + 2 : ℕ) : ℝ) * a m = ((q + 1 : ℕ) : ℝ) * a m + a m := by
      push_cast; ring
    rw [heq, hcast]
    linarith

lemma c43_fekete_div_ge (a : ℕ → ℝ)
    (h_nonneg : ∀ m, 0 ≤ a m)
    (h_super : ∀ m k, 1 ≤ m → 1 ≤ k → a m + a k ≤ a (m + k))
    (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : m ≤ n) :
    ((n / m : ℕ) : ℝ) * a m ≤ a n := by
  have hq : 1 ≤ n / m := Nat.div_pos hn hm
  have hdiv : (n / m) * m + n % m = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n m
  have hmul := c43_fekete_mul a h_super m hm (n / m) hq
  rcases Nat.eq_zero_or_pos (n % m) with hr | hr
  · have hEq : (n / m) * m = n := by omega
    rw [hEq] at hmul
    exact hmul
  · have hqm : 1 ≤ (n / m) * m := Nat.mul_pos hq hm
    have hstep := h_super ((n / m) * m) (n % m) hqm hr
    rw [hdiv] at hstep
    have hr0 := h_nonneg (n % m)
    linarith

lemma c43_fekete_tendsto (a : ℕ → ℝ)
    (h_nonneg : ∀ m, 0 ≤ a m)
    (h_super : ∀ m k, 1 ≤ m → 1 ≤ k → a m + a k ≤ a (m + k))
    (h_bdd : ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → a m / (m : ℝ) ≤ C) :
    Filter.Tendsto (fun n : ℕ => a n / (n : ℝ)) Filter.atTop
      (nhds (sSup { r : ℝ | ∃ m : ℕ, 1 ≤ m ∧ r = a m / (m : ℝ) })) := by
  set S : Set ℝ := { r : ℝ | ∃ m : ℕ, 1 ≤ m ∧ r = a m / (m : ℝ) }
  have hSne : S.Nonempty := ⟨a 1 / (1 : ℕ), 1, le_rfl, rfl⟩
  have hSbdd : BddAbove S := by
    rcases h_bdd with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro r ⟨m, hm, rfl⟩
    exact hC m hm
  set L : ℝ := sSup S
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : L - ε / 2 < L := by linarith
  rcases exists_lt_of_lt_csSup hSne hlt with ⟨r₀, ⟨m, hm, rfl⟩, hr₀⟩
  refine ⟨max m (Nat.ceil (2 * a m / ε) + 1), fun n hn => ?_⟩
  have hmn : m ≤ n := le_trans (le_max_left _ _) hn
  have hcn : Nat.ceil (2 * a m / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := le_trans hm hmn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hupper : a n / (n : ℝ) ≤ L := le_csSup hSbdd ⟨n, hn1, rfl⟩
  have hdiv_ge := c43_fekete_div_ge a h_nonneg h_super m hm n hmn
  have hrem_lt : ((n % m : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt n hm)
  have hdiv_eq : ((n / m : ℕ) : ℝ) * (m : ℝ) + ((n % m : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod n m : (n / m) * m + n % m = n)
  have hq_gt : (n : ℝ) / (m : ℝ) - 1 < ((n / m : ℕ) : ℝ) := by
    have h1 : (n : ℝ) - (m : ℝ) < ((n / m : ℕ) : ℝ) * (m : ℝ) := by linarith
    have h2 : ((n : ℝ) - (m : ℝ)) / (m : ℝ) < ((n / m : ℕ) : ℝ) :=
      (div_lt_iff₀ hm_pos).mpr h1
    have h3 : ((n : ℝ) - (m : ℝ)) / (m : ℝ) = (n : ℝ) / (m : ℝ) - 1 := by
      rw [sub_div, div_self (ne_of_gt hm_pos)]
    linarith
  have ham0 : 0 ≤ a m := h_nonneg m
  have hmul_le : ((n : ℝ) / (m : ℝ) - 1) * a m ≤ a n :=
    le_trans (mul_le_mul_of_nonneg_right (le_of_lt hq_gt) ham0) hdiv_ge
  have hlower1 : a m / (m : ℝ) - a m / (n : ℝ) ≤ a n / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have h4 : (a m / (m : ℝ) - a m / (n : ℝ)) * (n : ℝ) = ((n : ℝ) / (m : ℝ) - 1) * a m := by
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hn_pos), sub_mul, one_mul]
      ring
    linarith
  have hceil_lt : 2 * a m / ε < (n : ℝ) := by
    have h1 : 2 * a m / ε ≤ (Nat.ceil (2 * a m / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * a m / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hcn
    linarith
  have herr_lt : a m / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : 2 * a m < ε * (n : ℝ) := by
      have h2 := (div_lt_iff₀ hε).mp hceil_lt
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma c43_powDimN_eq_pow {N : ℕ} (dim : Fin N → ℕ) (m : ℕ) (s : Fin N) :
    powDimN dim m s = (dim s) ^ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change powDimN dim k s * dim s = (dim s) ^ (k + 1)
    rw [ih, pow_succ]

lemma c43_croftonPriceRd_le_dimBound {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} (T : Tensor N dim) :
    croftonSupRd x dirs μ T ≤
      ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
        (Real.log (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2) := by
  refine csSup_le (c43_croftonPriceRd_nonempty x dirs μ T) ?_
  rintro r ⟨A, _, rfl⟩
  exact c43_croftonEntropyRd_le_dimBound x dirs μ hμ (localFilterAct A T)

lemma c43_croftonPriceRd_pow_le_linear {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} (T : Tensor N dim) (m : ℕ) :
    croftonSupRd x dirs μ (tensorPowN T m) ≤
      (m : ℝ) * ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
        (Real.log (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2) := by
  refine le_trans (c43_croftonPriceRd_le_dimBound x dirs μ hμ (tensorPowN T m)) ?_
  rw [Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun L _ => ?_)
  have hcard : Fintype.card ((s : L) → Fin (powDimN dim m s.1)) =
      (Fintype.card ((s : L) → Fin (dim s.1))) ^ m := by
    simp only [Fintype.card_pi, Fintype.card_fin, c43_powDimN_eq_pow]
    rw [← Finset.prod_pow]
  rw [hcard, Nat.cast_pow, Real.log_pow]
  ring

lemma c43_croftonPriceRd_pow_div_le {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} (T : Tensor N dim)
    (m : ℕ) (hm : 1 ≤ m) :
    croftonSupRd x dirs μ (tensorPowN T m) / (m : ℝ) ≤
      ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
        (Real.log (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hm_pos, mul_comm]
  exact c43_croftonPriceRd_pow_le_linear x dirs μ hμ T m

lemma c43_localFilterAct_one {N : ℕ} {dim : Fin N → ℕ} (T : Tensor N dim) :
    localFilterAct (fun _ => 1) T = T := by
  ext idx
  unfold localFilterAct
  rw [Finset.sum_eq_single idx]
  · simp only [Matrix.one_apply_eq, Finset.prod_const_one, one_mul]
  · intro j _ hj
    have hne : ∃ s, idx s ≠ j s := by
      by_contra h
      exact hj (funext fun s => by by_contra hne; exact h ⟨s, hne⟩).symm
    rcases hne with ⟨s, hs⟩
    have hprod : (∏ t : Fin N, (1 : Matrix (Fin (dim t)) (Fin (dim t)) ℂ) (idx t) (j t)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (Matrix.one_apply_ne hs)
    rw [hprod, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ idx) h

lemma c43_localFilterAct_mul {N : ℕ} {dim : Fin N → ℕ}
    (B A : ∀ s : Fin N, Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (T : Tensor N dim) :
    localFilterAct B (localFilterAct A T) = localFilterAct (fun s => B s * A s) T := by
  ext idx
  simp only [localFilterAct, Matrix.mul_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod : (∏ s : Fin N, ∑ m : Fin (dim s), B s (idx s) m * A s m (k s)) =
      ∑ j : (s : Fin N) → Fin (dim s), ∏ s : Fin N, (B s (idx s) (j s) * A s (j s) (k s)) :=
    Fintype.prod_sum (fun s m => B s (idx s) m * A s m (k s))
  rw [hprod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

lemma c43_croftonEntropyRd_le_price {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} (T : Tensor N dim) :
    croftonEntropyRd x dirs μ T ≤ croftonSupRd x dirs μ T := by
  have h1 : croftonEntropyRd x dirs μ T =
      croftonEntropyRd x dirs μ (localFilterAct (fun _ => 1) T) := by
    rw [c43_localFilterAct_one]
  rw [h1]
  exact le_csSup (c43_croftonPriceRd_bddAbove x dirs μ hμ T)
    ⟨fun _ => 1, fun _ => isUnit_one, rfl⟩

lemma c43_localFilterAct_isUnit_cancel {N : ℕ} {dim : Fin N → ℕ}
    (A : ∀ s : Fin N, Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hA : ∀ s, IsUnit (A s)) :
    ∃ Ainv : ∀ s : Fin N, Matrix (Fin (dim s)) (Fin (dim s)) ℂ,
      (∀ s, IsUnit (Ainv s)) ∧ (∀ s, Ainv s * A s = 1) := by
  choose u hu using hA
  refine ⟨fun s => (u s).inv,
    fun s => ⟨⟨(u s).inv, (u s).val, (u s).inv_val, (u s).val_inv⟩, rfl⟩,
    fun s => ?_⟩
  rw [← hu s]
  exact (u s).inv_val

lemma c43_croftonPriceRd_localFilterAct_isUnit {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    {dim : Fin N → ℕ} (A : ∀ s : Fin N, Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hA : ∀ s, IsUnit (A s)) (T : Tensor N dim) :
    croftonSupRd x dirs μ (localFilterAct A T) =
      croftonSupRd x dirs μ T := by
  unfold croftonSupRd
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨fun s => B s * A s, fun s => (hB s).mul (hA s), ?_⟩
    rw [c43_localFilterAct_mul]
  · rintro ⟨B, hB, rfl⟩
    rcases c43_localFilterAct_isUnit_cancel A hA with ⟨Ainv, hAinv, hmul⟩
    refine ⟨fun s => B s * Ainv s, fun s => (hB s).mul (hAinv s), ?_⟩
    rw [c43_localFilterAct_mul]
    have hEq : (fun s => B s * Ainv s * A s) = B := by
      funext s
      rw [Matrix.mul_assoc, hmul s, Matrix.mul_one]
    rw [hEq]

def c44_kronFilter {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin m₁) ℂ) (B : Matrix (Fin m₂) (Fin m₂) ℂ) :
    Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) ℂ :=
  fun i j =>
    A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

lemma c44_kronFilter_one (m₁ m₂ : ℕ) :
    c44_kronFilter (1 : Matrix (Fin m₁) (Fin m₁) ℂ) (1 : Matrix (Fin m₂) (Fin m₂) ℂ) = 1 := by
  ext i j
  simp only [c44_kronFilter, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
      fun h => hij (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      simp only [hij, ↓reduceIte, h2, mul_zero]
    · simp only [hij, ↓reduceIte, h1, zero_mul]

lemma c44_kronFilter_mul {m₁ m₂ : ℕ}
    (A₁ A₂ : Matrix (Fin m₁) (Fin m₁) ℂ) (B₁ B₂ : Matrix (Fin m₂) (Fin m₂) ℂ) :
    c44_kronFilter A₁ B₁ * c44_kronFilter A₂ B₂ = c44_kronFilter (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  simp only [Matrix.mul_apply, c44_kronFilter]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  ring

lemma c44_kronFilter_isUnit {m₁ m₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin m₁) ℂ} {B : Matrix (Fin m₂) (Fin m₂) ℂ}
    (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (c44_kronFilter A B) := by
  rcases hA with ⟨uA, rfl⟩
  rcases hB with ⟨uB, rfl⟩
  refine ⟨⟨c44_kronFilter uA.val uB.val, c44_kronFilter uA.inv uB.inv, ?_, ?_⟩, rfl⟩
  · rw [c44_kronFilter_mul, uA.val_inv, uB.val_inv, c44_kronFilter_one]
  · rw [c44_kronFilter_mul, uA.inv_val, uB.inv_val, c44_kronFilter_one]

lemma c44_localFilterAct_kron {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (A : ∀ s : Fin N, Matrix (Fin (d₁ s)) (Fin (d₁ s)) ℂ)
    (B : ∀ s : Fin N, Matrix (Fin (d₂ s)) (Fin (d₂ s)) ℂ)
    (T : Tensor N d₁) (U : Tensor N d₂) :
    localFilterAct (fun s => c44_kronFilter (A s) (B s)) (tensorProd T U) =
      tensorProd (localFilterAct A T) (localFilterAct B U) := by
  funext idx
  simp only [localFilterAct, tensorProd, c44_kronFilter]
  let e : ((s : Fin N) → Fin (d₁ s)) × ((s : Fin N) → Fin (d₂ s)) ≃
      ((s : Fin N) → Fin (d₁ s * d₂ s)) :=
    { toFun := fun p s => finProdFinEquiv (p.1 s, p.2 s)
      invFun := fun f => (fun s => (finProdFinEquiv.symm (f s)).1,
                          fun s => (finProdFinEquiv.symm (f s)).2)
      left_inv := fun ⟨a, b⟩ => by
        ext s <;> simp only [Equiv.symm_apply_apply]
      right_inv := fun f => by
        funext s; simp only [Prod.mk.eta, Equiv.apply_symm_apply] }
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  have hprod : (∏ s : Fin N,
      A s (finProdFinEquiv.symm (idx s)).1 (finProdFinEquiv.symm (e (j₁, j₂) s)).1 *
      B s (finProdFinEquiv.symm (idx s)).2 (finProdFinEquiv.symm (e (j₁, j₂) s)).2) =
      (∏ s : Fin N, A s (finProdFinEquiv.symm (idx s)).1 (j₁ s)) *
      (∏ s : Fin N, B s (finProdFinEquiv.symm (idx s)).2 (j₂ s)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [e, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  have htu :
      T (fun s => (finProdFinEquiv.symm (e (j₁, j₂) s)).1) *
      U (fun s => (finProdFinEquiv.symm (e (j₁, j₂) s)).2) = T j₁ * U j₂ := by
    have h1 : (fun s => (finProdFinEquiv.symm (e (j₁, j₂) s)).1) = j₁ := by
      funext s; simp only [e, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    have h2 : (fun s => (finProdFinEquiv.symm (e (j₁, j₂) s)).2) = j₂ := by
      funext s; simp only [e, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    rw [h1, h2]
  rw [hprod, htu]
  ring

lemma c44_localFilterAct_ne_zero {N : ℕ} {dim : Fin N → ℕ}
    (A : ∀ s : Fin N, Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (hA : ∀ s, IsUnit (A s))
    {T : Tensor N dim} (hT : T ≠ 0) :
    localFilterAct A T ≠ 0 := by
  intro hzero
  obtain ⟨Ainv, _, hmul⟩ := c43_localFilterAct_isUnit_cancel A hA
  have h1 : localFilterAct Ainv (localFilterAct A T) = T := by
    rw [c43_localFilterAct_mul]
    have hfun : (fun s => Ainv s * A s) = (fun _ => 1) := funext hmul
    rw [hfun, c43_localFilterAct_one]
  have h2 : localFilterAct Ainv (0 : Tensor N dim) = 0 := by
    funext idx
    simp only [localFilterAct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rw [hzero, h2] at h1
  exact hT h1.symm

lemma c44_croftonPriceRd_tensorProd_superadd {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {d₁ d₂ : Fin N → ℕ} {T : Tensor N d₁} {U : Tensor N d₂} (hT : T ≠ 0) (hU : U ≠ 0) :
    croftonSupRd x dirs μ T + croftonSupRd x dirs μ U ≤
      croftonSupRd x dirs μ (tensorProd T U) := by
  have h1 : ∀ (A : ∀ s : Fin N, Matrix (Fin (d₁ s)) (Fin (d₁ s)) ℂ) (_ : ∀ s, IsUnit (A s))
      (B : ∀ s : Fin N, Matrix (Fin (d₂ s)) (Fin (d₂ s)) ℂ) (_ : ∀ s, IsUnit (B s)),
      croftonEntropyRd x dirs μ (localFilterAct A T) +
        croftonEntropyRd x dirs μ (localFilterAct B U) ≤
        croftonSupRd x dirs μ (tensorProd T U) := by
    intro A hA B hB
    have hAT : localFilterAct A T ≠ 0 := c44_localFilterAct_ne_zero A hA hT
    have hBU : localFilterAct B U ≠ 0 := c44_localFilterAct_ne_zero B hB hU
    rw [← c43_croftonEntropyRd_tensorProd x dirs μ hAT hBU, ← c44_localFilterAct_kron]
    have hAB : ∀ s, IsUnit (c44_kronFilter (A s) (B s)) :=
      fun s => c44_kronFilter_isUnit (hA s) (hB s)
    calc croftonEntropyRd x dirs μ
            (localFilterAct (fun s => c44_kronFilter (A s) (B s)) (tensorProd T U))
        ≤ croftonSupRd x dirs μ
            (localFilterAct (fun s => c44_kronFilter (A s) (B s)) (tensorProd T U)) :=
          c43_croftonEntropyRd_le_price x dirs μ hμ _
      _ = croftonSupRd x dirs μ (tensorProd T U) :=
          c43_croftonPriceRd_localFilterAct_isUnit x dirs μ _ hAB (tensorProd T U)
  have h2 : ∀ (A : ∀ s : Fin N, Matrix (Fin (d₁ s)) (Fin (d₁ s)) ℂ), (∀ s, IsUnit (A s)) →
      croftonEntropyRd x dirs μ (localFilterAct A T) + croftonSupRd x dirs μ U ≤
        croftonSupRd x dirs μ (tensorProd T U) := by
    intro A hA
    have hUle : croftonSupRd x dirs μ U ≤
        croftonSupRd x dirs μ (tensorProd T U) -
          croftonEntropyRd x dirs μ (localFilterAct A T) := by
      refine csSup_le
        ⟨croftonEntropyRd x dirs μ (localFilterAct (fun _ => 1) U),
          fun _ => 1, fun _ => isUnit_one, rfl⟩ ?_
      rintro r ⟨B, hB, rfl⟩
      linarith [h1 A hA B hB]
    linarith
  have hTle : croftonSupRd x dirs μ T ≤
      croftonSupRd x dirs μ (tensorProd T U) - croftonSupRd x dirs μ U := by
    refine csSup_le
      ⟨croftonEntropyRd x dirs μ (localFilterAct (fun _ => 1) T),
        fun _ => 1, fun _ => isUnit_one, rfl⟩ ?_
    rintro r ⟨A, hA, rfl⟩
    linarith [h2 A hA]
  linarith

lemma c44_diagonal_one_apply (N : ℕ) (idx : (s : Fin N) → Fin 1) :
    diagonal N 1 idx = 1 := by
  unfold diagonal
  simp [Fin.eq_zero]

lemma c44_diagonal_one_ne_zero (N : ℕ) : diagonal N 1 ≠ 0 := by
  intro h
  have h0 := congr_fun h (fun _ => 0)
  rw [c44_diagonal_one_apply] at h0
  exact one_ne_zero h0

lemma c44_tensorPowN_ne_zero {N : ℕ} {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) :
    ∀ m : ℕ, tensorPowN T m ≠ 0
  | 0 => c44_diagonal_one_ne_zero N
  | m + 1 => c23_tensorProd_ne_zero (c44_tensorPowN_ne_zero hT m) hT

def c44_powDimN_add_equiv {N : ℕ} (dim : Fin N → ℕ) (m : ℕ) :
    (k : ℕ) → (s : Fin N) →
    Fin (powDimN dim m s * powDimN dim k s) ≃ Fin (powDimN dim (m + k) s)
  | 0, s =>
    finProdFinEquiv.symm.trans
      { toFun := fun p : Fin (powDimN dim m s) × Fin (powDimN dim 0 s) => p.1
        invFun := fun i => (i, (⟨0, Nat.zero_lt_one⟩ : Fin 1))
        left_inv := fun ⟨_, b⟩ =>
          Prod.ext rfl (Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (b.isLt : b.val < 1))).symm)
        right_inv := fun _ => rfl }
  | k + 1, s =>
    (finProdFinEquiv.symm.trans
      ((Equiv.refl _).prodCongr finProdFinEquiv.symm)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((finProdFinEquiv.trans (c44_powDimN_add_equiv dim m k s)).prodCongr
          (Equiv.refl _)).trans finProdFinEquiv))

lemma c44_powDimN_add_equiv_symm {N : ℕ} (dim : Fin N → ℕ) (m k : ℕ) (s : Fin N)
    (x : Fin (powDimN dim (m + (k + 1)) s)) :
    finProdFinEquiv.symm ((c44_powDimN_add_equiv dim m (k + 1) s).symm x) =
      ((finProdFinEquiv.symm ((c44_powDimN_add_equiv dim m k s).symm (finProdFinEquiv.symm x).1)).1,
       finProdFinEquiv
         ((finProdFinEquiv.symm ((c44_powDimN_add_equiv dim m k s).symm (finProdFinEquiv.symm x).1)).2,
          (finProdFinEquiv.symm x).2)) := by
  exact Equiv.symm_apply_apply finProdFinEquiv _

lemma c44_tensorPowN_add_reindex {N : ℕ} {dim : Fin N → ℕ} (T : Tensor N dim) (m : ℕ) :
    ∀ k : ℕ,
      c43_reindexTensor (c44_powDimN_add_equiv dim m k)
        (tensorProd (tensorPowN T m) (tensorPowN T k)) =
      tensorPowN T (m + k)
  | 0 => by
    funext idx
    have hdiag : tensorPowN T 0
        (fun s => (finProdFinEquiv.symm ((c44_powDimN_add_equiv dim m 0 s).symm (idx s))).2) = 1 :=
      c44_diagonal_one_apply N _
    change tensorPowN T m (fun s => (finProdFinEquiv.symm ((c44_powDimN_add_equiv dim m 0 s).symm (idx s))).1) *
        tensorPowN T 0 (fun s => (finProdFinEquiv.symm ((c44_powDimN_add_equiv dim m 0 s).symm (idx s))).2) =
      tensorPowN T m idx
    rw [hdiag, mul_one]
    congr 1
    funext s
    exact congr_arg Prod.fst
      (Equiv.symm_apply_apply
        (finProdFinEquiv : Fin (powDimN dim m s) × Fin (powDimN dim 0 s) ≃ _)
        (idx s, (⟨0, Nat.zero_lt_one⟩ : Fin 1)))
  | k + 1 => by
    funext idx
    have hstep := congr_fun (c44_tensorPowN_add_reindex T m k)
      (fun s => (finProdFinEquiv.symm (idx s)).1)
    change tensorProd (tensorPowN T m) (tensorPowN T (k + 1))
        (fun s => (c44_powDimN_add_equiv dim m (k + 1) s).symm (idx s)) =
      tensorProd (tensorPowN T (m + k)) T idx
    simp only [tensorProd, c44_powDimN_add_equiv_symm]
    rw [← hstep]
    simp only [c43_reindexTensor, tensorProd, tensorPowN, Equiv.symm_apply_apply]
    ring

def c44_powDimN_prod_equiv {N : ℕ} (d₁ d₂ : Fin N → ℕ) :
    (m : ℕ) → (s : Fin N) →
    Fin (powDimN d₁ m s * powDimN d₂ m s) ≃
      Fin (powDimN (fun s => d₁ s * d₂ s) m s)
  | 0, _ => finCongr (mul_one 1)
  | m + 1, s =>
    (finProdFinEquiv.symm.trans
      (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm)).trans
      ((Equiv.prodProdProdComm _ _ _ _).trans
        (((finProdFinEquiv.trans (c44_powDimN_prod_equiv d₁ d₂ m s)).prodCongr
          finProdFinEquiv).trans finProdFinEquiv))

lemma c44_powDimN_prod_equiv_symm {N : ℕ} (d₁ d₂ : Fin N → ℕ) (m : ℕ) (s : Fin N)
    (x : Fin (powDimN (fun s => d₁ s * d₂ s) (m + 1) s)) :
    finProdFinEquiv.symm ((c44_powDimN_prod_equiv d₁ d₂ (m + 1) s).symm x) =
      (finProdFinEquiv
         ((finProdFinEquiv.symm ((c44_powDimN_prod_equiv d₁ d₂ m s).symm (finProdFinEquiv.symm x).1)).1,
          (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1),
       finProdFinEquiv
         ((finProdFinEquiv.symm ((c44_powDimN_prod_equiv d₁ d₂ m s).symm (finProdFinEquiv.symm x).1)).2,
          (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2)) := by
  exact Equiv.symm_apply_apply finProdFinEquiv _

lemma c44_tensorPowN_prod_reindex {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (T : Tensor N d₁) (U : Tensor N d₂) :
    ∀ m : ℕ,
      c43_reindexTensor (c44_powDimN_prod_equiv d₁ d₂ m)
        (tensorProd (tensorPowN T m) (tensorPowN U m)) =
      tensorPowN (tensorProd T U) m
  | 0 => by
    funext idx
    have h1 : tensorPowN T 0
        (fun s => (finProdFinEquiv.symm ((c44_powDimN_prod_equiv d₁ d₂ 0 s).symm (idx s))).1) = 1 :=
      c44_diagonal_one_apply N _
    have h2 : tensorPowN U 0
        (fun s => (finProdFinEquiv.symm ((c44_powDimN_prod_equiv d₁ d₂ 0 s).symm (idx s))).2) = 1 :=
      c44_diagonal_one_apply N _
    have h3 : tensorPowN (tensorProd T U) 0 idx = 1 :=
      c44_diagonal_one_apply N _
    change tensorPowN T 0 (fun s => (finProdFinEquiv.symm ((c44_powDimN_prod_equiv d₁ d₂ 0 s).symm (idx s))).1) *
        tensorPowN U 0 (fun s => (finProdFinEquiv.symm ((c44_powDimN_prod_equiv d₁ d₂ 0 s).symm (idx s))).2) =
      tensorPowN (tensorProd T U) 0 idx
    rw [h1, h2, h3, mul_one]
  | m + 1 => by
    funext idx
    have hstep := congr_fun (c44_tensorPowN_prod_reindex T U m)
      (fun s => (finProdFinEquiv.symm (idx s)).1)
    change tensorProd (tensorPowN T (m + 1)) (tensorPowN U (m + 1))
        (fun s => (c44_powDimN_prod_equiv d₁ d₂ (m + 1) s).symm (idx s)) =
      tensorProd (tensorPowN (tensorProd T U) m) (tensorProd T U) idx
    simp only [tensorProd, c44_powDimN_prod_equiv_symm]
    rw [← hstep]
    simp only [c43_reindexTensor, tensorProd, tensorPowN, Equiv.symm_apply_apply]
    ring

def c44_powDimN_mul_equiv {N : ℕ} (dim : Fin N → ℕ) (k : ℕ) :
    (m : ℕ) → (s : Fin N) →
    Fin (powDimN (powDimN dim k) m s) ≃ Fin (powDimN dim (k * m) s)
  | 0, _ => Equiv.refl (Fin 1)
  | m + 1, s =>
    (finProdFinEquiv.symm.trans
      ((c44_powDimN_mul_equiv dim k m s).prodCongr (Equiv.refl _))).trans
      (finProdFinEquiv.trans (c44_powDimN_add_equiv dim (k * m) k s))

lemma c44_powDimN_mul_equiv_symm {N : ℕ} (dim : Fin N → ℕ) (k m : ℕ) (s : Fin N)
    (x : Fin (powDimN dim (k * (m + 1)) s)) :
    finProdFinEquiv.symm ((c44_powDimN_mul_equiv dim k (m + 1) s).symm x) =
      ((c44_powDimN_mul_equiv dim k m s).symm
          (finProdFinEquiv.symm ((c44_powDimN_add_equiv dim (k * m) k s).symm x)).1,
       (finProdFinEquiv.symm ((c44_powDimN_add_equiv dim (k * m) k s).symm x)).2) := by
  exact Equiv.symm_apply_apply finProdFinEquiv _

lemma c44_tensorPowN_mul_reindex {N : ℕ} {dim : Fin N → ℕ} (T : Tensor N dim) (k : ℕ) :
    ∀ m : ℕ,
      c43_reindexTensor (c44_powDimN_mul_equiv dim k m)
        (tensorPowN (tensorPowN T k) m) =
      tensorPowN T (k * m)
  | 0 => by
    funext idx
    have h1 : tensorPowN (tensorPowN T k) 0
        (fun s => (c44_powDimN_mul_equiv dim k 0 s).symm (idx s)) = 1 :=
      c44_diagonal_one_apply N _
    have h2 : tensorPowN T (k * 0) idx = 1 :=
      c44_diagonal_one_apply N _
    change tensorPowN (tensorPowN T k) 0
        (fun s => (c44_powDimN_mul_equiv dim k 0 s).symm (idx s)) =
      tensorPowN T (k * 0) idx
    rw [h1, h2]
  | m + 1 => by
    funext idx
    have ih := c44_tensorPowN_mul_reindex T k m
    have hadd := congr_fun (c44_tensorPowN_add_reindex T (k * m) k) idx
    refine Eq.trans ?_ hadd
    change tensorProd (tensorPowN (tensorPowN T k) m) (tensorPowN T k)
        (fun s => (c44_powDimN_mul_equiv dim k (m + 1) s).symm (idx s)) =
      c43_reindexTensor (c44_powDimN_add_equiv dim (k * m) k)
        (tensorProd (tensorPowN T (k * m)) (tensorPowN T k)) idx
    simp only [tensorProd, c43_reindexTensor, c44_powDimN_mul_equiv_symm]
    have h1 := congr_fun ih (fun s =>
      (finProdFinEquiv.symm ((c44_powDimN_add_equiv dim (k * m) k s).symm (idx s))).1)
    simp only [c43_reindexTensor] at h1
    rw [h1]

lemma c44_regCroftonPriceRd_tendsto {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) :
    Filter.Tendsto (fun m : ℕ => croftonSupRd x dirs μ (tensorPowN T m) / (m : ℝ))
      Filter.atTop (nhds (regCroftonSupRd x dirs μ T)) := by
  refine c43_fekete_tendsto (fun m => croftonSupRd x dirs μ (tensorPowN T m))
    (fun m => c43_croftonPriceRd_nonneg x dirs μ hμ _) ?_ ?_
  · intro m k _ _
    have hsup := c44_croftonPriceRd_tensorProd_superadd x dirs μ hμ
      (c44_tensorPowN_ne_zero hT m) (c44_tensorPowN_ne_zero hT k)
    have hre := c43_croftonPriceRd_reindex x dirs μ (c44_powDimN_add_equiv dim m k)
      (tensorProd (tensorPowN T m) (tensorPowN T k))
    rw [c44_tensorPowN_add_reindex] at hre
    linarith
  · exact ⟨∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
        (Real.log (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2),
      fun m hm => c43_croftonPriceRd_pow_div_le x dirs μ hμ T m hm⟩

lemma c44_regCroftonPriceRd_superadd {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {d₁ d₂ : Fin N → ℕ} {T : Tensor N d₁} {U : Tensor N d₂} (hT : T ≠ 0) (hU : U ≠ 0) :
    regCroftonSupRd x dirs μ T + regCroftonSupRd x dirs μ U ≤
      regCroftonSupRd x dirs μ (tensorProd T U) := by
  have h1 := (c44_regCroftonPriceRd_tendsto x dirs μ hμ hT).add
    (c44_regCroftonPriceRd_tendsto x dirs μ hμ hU)
  have h2 := c44_regCroftonPriceRd_tendsto x dirs μ hμ (c23_tensorProd_ne_zero hT hU)
  refine le_of_tendsto_of_tendsto h1 h2 (Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hsup := c44_croftonPriceRd_tensorProd_superadd x dirs μ hμ
    (c44_tensorPowN_ne_zero hT m) (c44_tensorPowN_ne_zero hU m)
  have hre := c43_croftonPriceRd_reindex x dirs μ (c44_powDimN_prod_equiv d₁ d₂ m)
    (tensorProd (tensorPowN T m) (tensorPowN U m))
  rw [c44_tensorPowN_prod_reindex] at hre
  dsimp only
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)

lemma c44_regCroftonPriceRd_pow {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    regCroftonSupRd x dirs μ (tensorPowN T k) =
      (k : ℝ) * regCroftonSupRd x dirs μ T := by
  have h1 := c44_regCroftonPriceRd_tendsto x dirs μ hμ (c44_tensorPowN_ne_zero hT k)
  have hmul_top : Filter.Tendsto (fun m : ℕ => k * m) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun m hm => le_trans hm (Nat.le_mul_of_pos_left m (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))⟩
  have h2 := ((c44_regCroftonPriceRd_tendsto x dirs μ hμ hT).comp hmul_top).const_mul (k : ℝ)
  have hEq : (fun m : ℕ => (k : ℝ) * (croftonSupRd x dirs μ (tensorPowN T (k * m)) / ((k * m : ℕ) : ℝ))) =ᶠ[Filter.atTop]
      (fun m : ℕ => croftonSupRd x dirs μ (tensorPowN (tensorPowN T k) m) / (m : ℝ)) := by
    refine Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩
    have hre := c43_croftonPriceRd_reindex x dirs μ (c44_powDimN_mul_equiv dim k m)
      (tensorPowN (tensorPowN T k) m)
    rw [c44_tensorPowN_mul_reindex] at hre
    dsimp only
    rw [hre, Nat.cast_mul]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))
    field_simp [hk0, hm0]
  exact tendsto_nhds_unique h1 (h2.congr' hEq)

lemma c44_regCroftonPriceRd_nonneg {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) :
    0 ≤ regCroftonSupRd x dirs μ T := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (c44_regCroftonPriceRd_tendsto x dirs μ hμ hT)
    (Filter.eventually_atTop.2 ⟨1, fun m _ =>
      div_nonneg (c43_croftonPriceRd_nonneg x dirs μ hμ _) (Nat.cast_nonneg m)⟩)

lemma c44_mul_croftonPriceRd_le_pow {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) :
    ∀ m : ℕ, (m : ℝ) * croftonSupRd x dirs μ T ≤
      croftonSupRd x dirs μ (tensorPowN T m)
  | 0 => by
    rw [Nat.cast_zero, zero_mul]
    exact c43_croftonPriceRd_nonneg x dirs μ hμ (tensorPowN T 0)
  | m + 1 => by
    have ih := c44_mul_croftonPriceRd_le_pow x dirs μ hμ hT m
    have hsup := c44_croftonPriceRd_tensorProd_superadd x dirs μ hμ
      (c44_tensorPowN_ne_zero hT m) hT
    change ((m + 1 : ℕ) : ℝ) * croftonSupRd x dirs μ T ≤
      croftonSupRd x dirs μ (tensorProd (tensorPowN T m) T)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

lemma c44_croftonPriceRd_le_reg {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) :
    croftonSupRd x dirs μ T ≤ regCroftonSupRd x dirs μ T := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (c44_regCroftonPriceRd_tendsto x dirs μ hμ hT)
    (Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hmul := c44_mul_croftonPriceRd_le_pow x dirs μ hμ hT m
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hm_pos)
  have heq : (m : ℝ) * croftonSupRd x dirs μ T / (m : ℝ) =
      croftonSupRd x dirs μ T := by
    field_simp [hm0]
  linarith

lemma c44_regCroftonPriceRd_le_dimBound {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) :
    regCroftonSupRd x dirs μ T ≤
      ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
        (Real.log (Fintype.card ((s : L) → Fin (dim s.1)) : ℝ) / Real.log 2) := by
  refine le_of_tendsto_of_tendsto (c44_regCroftonPriceRd_tendsto x dirs μ hμ hT)
    tendsto_const_nhds
    (Filter.eventually_atTop.2 ⟨1, fun m hm => c43_croftonPriceRd_pow_div_le x dirs μ hμ T m hm⟩)

lemma c44_dim_pos_of_ne_zero {N : ℕ} {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0)
    (s : Fin N) : 0 < dim s := by
  by_contra h
  apply hT
  funext idx
  have hlt : (idx s).val < dim s := (idx s).isLt
  exfalso
  omega

lemma c44_card_cut_pos {N : ℕ} {dim : Fin N → ℕ} (hdim : ∀ s, 0 < dim s) (L : Finset (Fin N)) :
    0 < Fintype.card ((s : L) → Fin (dim s.1)) :=
  Fintype.card_pos_iff.2 ⟨fun s => ⟨0, hdim s.1⟩⟩

lemma c44_card_cut_mul {N : ℕ} (d₁ d₂ : Fin N → ℕ) (L : Finset (Fin N)) :
    Fintype.card ((s : L) → Fin (d₁ s.1 * d₂ s.1)) =
      Fintype.card ((s : L) → Fin (d₁ s.1)) * Fintype.card ((s : L) → Fin (d₂ s.1)) := by
  let e : (((s : L) → Fin (d₁ s.1)) × ((s : L) → Fin (d₂ s.1))) ≃
      ((s : L) → Fin (d₁ s.1 * d₂ s.1)) :=
    { toFun := fun p s => finProdFinEquiv (p.1 s, p.2 s)
      invFun := fun f => (fun s => (finProdFinEquiv.symm (f s)).1,
                          fun s => (finProdFinEquiv.symm (f s)).2)
      left_inv := fun ⟨a, b⟩ => by
        ext s <;> simp only [Equiv.symm_apply_apply]
      right_inv := fun f => by
        funext s; simp only [Prod.mk.eta, Equiv.apply_symm_apply] }
  rw [← Fintype.card_congr e, Fintype.card_prod]

lemma c44_dimBoundRd_tensorProd {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    {d₁ d₂ : Fin N → ℕ} (hd₁ : ∀ s, 0 < d₁ s) (hd₂ : ∀ s, 0 < d₂ s) :
    (∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
        (Real.log (Fintype.card ((s : L) → Fin (d₁ s.1 * d₂ s.1)) : ℝ) / Real.log 2)) =
      (∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
        (Real.log (Fintype.card ((s : L) → Fin (d₁ s.1)) : ℝ) / Real.log 2)) +
      (∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
        (Real.log (Fintype.card ((s : L) → Fin (d₂ s.1)) : ℝ) / Real.log 2)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [c44_card_cut_mul, Nat.cast_mul]
  have h1 : (Fintype.card ((s : L) → Fin (d₁ s.1)) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (c44_card_cut_pos hd₁ L)
  have h2 : (Fintype.card ((s : L) → Fin (d₂ s.1)) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (c44_card_cut_pos hd₂ L)
  rw [Real.log_mul h1 h2, add_div, mul_add]

lemma c44_regCroftonPriceRd_add_of_dim_tight {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {d₁ d₂ : Fin N → ℕ} {T : Tensor N d₁} {U : Tensor N d₂} (hT : T ≠ 0) (hU : U ≠ 0)
    (hT_tight : regCroftonSupRd x dirs μ T =
      ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
        (Real.log (Fintype.card ((s : L) → Fin (d₁ s.1)) : ℝ) / Real.log 2))
    (hU_tight : regCroftonSupRd x dirs μ U =
      ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
        (Real.log (Fintype.card ((s : L) → Fin (d₂ s.1)) : ℝ) / Real.log 2)) :
    regCroftonSupRd x dirs μ (tensorProd T U) =
      regCroftonSupRd x dirs μ T + regCroftonSupRd x dirs μ U := by
  have hsup := c44_regCroftonPriceRd_superadd x dirs μ hμ hT hU
  have hub := c44_regCroftonPriceRd_le_dimBound x dirs μ hμ (c23_tensorProd_ne_zero hT hU)
  rw [c44_dimBoundRd_tensorProd x dirs μ
    (c44_dim_pos_of_ne_zero hT) (c44_dim_pos_of_ne_zero hU)] at hub
  linarith

lemma c44_regCroftonPriceRd_diagonal_one {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u) :
    regCroftonSupRd x dirs μ (diagonal N 1) = 0 := by
  have hge := c44_regCroftonPriceRd_nonneg x dirs μ hμ (c44_diagonal_one_ne_zero N)
  have hle := c44_regCroftonPriceRd_le_dimBound x dirs μ hμ (c44_diagonal_one_ne_zero N)
  have hzero : (∑ L : Finset (Fin N), croftonWeightRd x dirs μ L *
      (Real.log (Fintype.card ((s : L) → Fin 1) : ℝ) / Real.log 2)) = 0 := by
    refine Finset.sum_eq_zero fun L _ => ?_
    have hcard : Fintype.card ((s : L) → Fin 1) = 1 := by
      rw [Fintype.card_fun, Fintype.card_fin, one_pow]
    rw [hcard, Nat.cast_one, Real.log_one, zero_div, mul_zero]
  linarith

lemma c44_regCroftonPriceRd_pow_all {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) (k : ℕ) :
    regCroftonSupRd x dirs μ (tensorPowN T k) =
      (k : ℝ) * regCroftonSupRd x dirs μ T := by
  cases k with
  | zero =>
    change regCroftonSupRd x dirs μ (diagonal N 1) =
      ((0 : ℕ) : ℝ) * regCroftonSupRd x dirs μ T
    rw [c44_regCroftonPriceRd_diagonal_one x dirs μ hμ, Nat.cast_zero, zero_mul]
  | succ k =>
    exact c44_regCroftonPriceRd_pow x dirs μ hμ hT (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

lemma c45_cutRankBoundRd_nonneg {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) :
    0 ≤ cutRankBoundRd x dirs μ T := by
  unfold cutRankBoundRd
  apply Finset.sum_nonneg
  intro L _
  apply mul_nonneg (c42_croftonWeightRd_nonneg x dirs μ hμ L)
  apply div_nonneg
  · exact Real.log_nonneg (by exact_mod_cast c23_cutRank_pos hT L)
  · exact le_of_lt (Real.log_pos (by norm_num))

lemma c45_cutRankBoundRd_localFilterAct_le {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {dim : Fin N → ℕ} (A : (s : Fin N) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (T : Tensor N dim) (hAT : localFilterAct A T ≠ 0) :
    cutRankBoundRd x dirs μ (localFilterAct A T) ≤ cutRankBoundRd x dirs μ T := by
  unfold cutRankBoundRd
  apply Finset.sum_le_sum
  intro L _
  apply mul_le_mul_of_nonneg_left _ (c42_croftonWeightRd_nonneg x dirs μ hμ L)
  apply div_le_div_of_nonneg_right _ (le_of_lt (Real.log_pos (by norm_num)))
  have hpos : (0 : ℝ) < (cutRank (localFilterAct A T) L : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (c23_cutRank_pos hAT L)
  have hle : (cutRank (localFilterAct A T) L : ℝ) ≤ (cutRank T L : ℝ) := by
    exact_mod_cast c23_cutRank_localFilterAct_le A T L
  exact Real.log_le_log hpos hle

lemma c45_cutRankBoundRd_tensorProd {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    {d₁ d₂ : Fin N → ℕ} {T : Tensor N d₁} {U : Tensor N d₂}
    (hT : T ≠ 0) (hU : U ≠ 0) :
    cutRankBoundRd x dirs μ (tensorProd T U) =
      cutRankBoundRd x dirs μ T + cutRankBoundRd x dirs μ U := by
  unfold cutRankBoundRd
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L _
  have hTpos : (cutRank T L : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (c23_cutRank_pos hT L))
  have hUpos : (cutRank U L : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (c23_cutRank_pos hU L))
  rw [c23_cutRank_tensorProd, Nat.cast_mul, Real.log_mul hTpos hUpos, add_div, mul_add]

lemma c45_cutRankBoundRd_diagonal_le {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u)
    {q : ℕ} (hq : 1 ≤ q) :
    cutRankBoundRd x dirs μ (diagonal N q) ≤
      (∑ L : Finset (Fin N), croftonWeightRd x dirs μ L) * (Real.log (q : ℝ) / Real.log 2) := by
  unfold cutRankBoundRd
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro L _
  rcases Finset.eq_empty_or_nonempty L with rfl | hL
  · simp only [c42_croftonWeightRd_empty, zero_mul, le_refl]
  · obtain ⟨i, hi⟩ := hL
    have : NeZero N := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
    have hD : diagonal N q ≠ 0 := c4_diagonal_ne_zero N q hq
    apply mul_le_mul_of_nonneg_left _ (c42_croftonWeightRd_nonneg x dirs μ hμ L)
    apply div_le_div_of_nonneg_right _ (le_of_lt (Real.log_pos (by norm_num)))
    have hpos : (0 : ℝ) < (cutRank (diagonal N q) L : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (c23_cutRank_pos hD L)
    have hle : (cutRank (diagonal N q) L : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast c25_cutRank_diagonal_le q L ⟨i, hi⟩
    exact Real.log_le_log hpos hle

lemma c45_cutRankBoundRd_diagonal_one {N d : ℕ} (x : Fin N → (Fin d → ℝ))
    (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ) (hμ : ∀ u ∈ dirs, 0 ≤ μ u) :
    cutRankBoundRd x dirs μ (diagonal N 1) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · unfold cutRankBoundRd
    apply Finset.sum_eq_zero
    intro L _
    have hL : L = ∅ := by
      ext i
      exact i.elim0
    simp only [hL, c42_croftonWeightRd_empty, zero_mul]
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    have hle := c45_cutRankBoundRd_diagonal_le x dirs μ hμ (Nat.le_refl 1)
    simp only [Nat.cast_one, Real.log_one, zero_div, mul_zero] at hle
    have hge := c45_cutRankBoundRd_nonneg x dirs μ hμ (c4_diagonal_ne_zero N 1 (Nat.le_refl 1))
    exact le_antisymm hle hge

lemma c46_cutRankBoundRd_tensorPowN {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) (m : ℕ) :
    cutRankBoundRd x dirs μ (tensorPowN T m) =
      (m : ℝ) * cutRankBoundRd x dirs μ T := by
  induction m with
  | zero =>
    simp only [tensorPowN, Nat.cast_zero, zero_mul]
    exact c45_cutRankBoundRd_diagonal_one x dirs μ hμ
  | succ m ih =>
    change cutRankBoundRd x dirs μ (tensorProd (tensorPowN T m) T) = _
    rw [c45_cutRankBoundRd_tensorProd x dirs μ (c44_tensorPowN_ne_zero hT m) hT, ih]
    push_cast
    ring

lemma c46_cutEntropy_diagonal_eq {N q : ℕ} (hq : 1 ≤ q) (L : Finset (Fin N))
    (hL : L.Nonempty) (hLc : L ≠ Finset.univ) :
    cutEntropy (diagonal N q) L = Real.log (q : ℝ) / Real.log 2 := by
  obtain ⟨s0, hs0⟩ := hL
  have : NeZero N := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) s0.2)⟩
  have hLc' : ∃ s : Fin N, s ∉ L := by
    by_contra h
    apply hLc
    ext s
    simp only [Finset.mem_univ, iff_true]
    exact Classical.not_not.mp fun hs => h ⟨s, hs⟩
  rw [c4_cutEntropy_eq_rdm_entropy]
  let d : ((s : L) → Fin q) → ℝ := fun i => if ∀ s t : L, i s = i t then (q : ℝ)⁻¹ else 0
  have hdiag : reducedDensityMatrix (diagonal N q) L = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [c4_reducedDensityMatrix_diagonal N q L ⟨s0, hs0⟩ hLc']
    congr 1
    funext i
    simp only [d]
    split_ifs <;> simp
  rw [c3_cutEntropy_diagonal_matrix (reducedDensityMatrix_isHermitian (diagonal N q) L) d hdiag]
  have hsum : ∑ i : (s : L) → Fin q, d i * Real.log (d i) / Real.log 2 =
      ∑ _k : Fin q, (q : ℝ)⁻¹ * Real.log (q : ℝ)⁻¹ / Real.log 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun k : Fin q => fun _ : L => k)))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hdk : d (fun _ => k) = (q : ℝ)⁻¹ := by
          dsimp only [d]
          simp only [implies_true, ↓reduceIte]
        rw [hdk]
      · intro k₁ _ k₂ _ hk
        exact congr_fun hk ⟨s0, hs0⟩
    · intro i _ hi
      have hnot : ¬ ∀ s t : L, i s = i t := by
        intro hall
        apply hi
        rw [Finset.mem_image]
        refine ⟨i ⟨s0, hs0⟩, Finset.mem_univ _, ?_⟩
        funext t
        exact hall ⟨s0, hs0⟩ t
      have hdi : d i = 0 := by
        dsimp only [d]
        simp only [hnot, ↓reduceIte]
      rw [hdi, zero_mul, zero_div]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.log_inv]
  have hq_ne : (q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq))
  calc -((q : ℝ) * ((q : ℝ)⁻¹ * -Real.log (q : ℝ) / Real.log 2))
      = ((q : ℝ) * (q : ℝ)⁻¹) * (Real.log (q : ℝ) / Real.log 2) := by ring
    _ = 1 * (Real.log (q : ℝ) / Real.log 2) := by rw [mul_inv_cancel₀ hq_ne]
    _ = Real.log (q : ℝ) / Real.log 2 := one_mul _

lemma c46_croftonEntropyRd_diagonal {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    {q : ℕ} (hq : 1 ≤ q) :
    croftonEntropyRd x dirs μ (diagonal N q) =
      (∑ L : Finset (Fin N), croftonWeightRd x dirs μ L) *
        (Real.log (q : ℝ) / Real.log 2) := by
  rw [Finset.sum_mul]
  change ∑ L : Finset (Fin N), croftonWeightRd x dirs μ L * cutEntropy (diagonal N q) L = _
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases hL : L.Nonempty
  · by_cases hLc : L = Finset.univ
    · rw [hLc, c42_croftonWeightRd_univ, zero_mul, zero_mul]
    · rw [c46_cutEntropy_diagonal_eq hq L hL hLc]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hL, c42_croftonWeightRd_empty, zero_mul, zero_mul]

lemma c46_localFilterAct_mul {N : ℕ} {dim : Fin N → ℕ}
    (B A : (s : Fin N) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (T : Tensor N dim) :
    localFilterAct B (localFilterAct A T) = localFilterAct (fun s => B s * A s) T := by
  funext i
  simp only [localFilterAct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hprod : (∏ s : Fin N, (B s * A s) (i s) (j s)) =
      ∑ k : (s : Fin N) → Fin (dim s), ∏ s : Fin N, B s (i s) (k s) * A s (k s) (j s) := by
    simp only [Matrix.mul_apply]
    exact Fintype.prod_sum (fun s k => B s (i s) k * A s k (j s))
  rw [hprod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

lemma c46_localFilterAct_ne_zero_of_isUnit {N : ℕ} {dim : Fin N → ℕ}
    (A : (s : Fin N) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hA : ∀ s : Fin N, IsUnit (A s)) {T : Tensor N dim} (hT : T ≠ 0) :
    localFilterAct A T ≠ 0 := by
  intro hAT
  apply hT
  have hinv : localFilterAct (fun s => (hA s).unit.inv)
      (localFilterAct A T) = T := by
    rw [c46_localFilterAct_mul]
    have h1 : (fun s => (hA s).unit.inv * A s) =
        (fun _ => (1 : Matrix _ _ ℂ)) := by
      funext s
      calc (hA s).unit.inv * A s
          = (hA s).unit.inv * (hA s).unit.val :=
            congrArg ((hA s).unit.inv * ·) (hA s).unit_spec.symm
        _ = 1 := (hA s).unit.inv_val
    rw [h1, c24_localFilterAct_id_clean]
  rw [hAT] at hinv
  have hzero : localFilterAct (fun s => (hA s).unit.inv)
      (0 : Tensor N dim) = 0 := by
    funext i
    simp only [localFilterAct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rw [hzero] at hinv
  exact hinv.symm

lemma c46_tensorProd_ne_zero {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    {T : Tensor N d₁} {U : Tensor N d₂} (hT : T ≠ 0) (hU : U ≠ 0) :
    tensorProd T U ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, T i ≠ 0 := by by_contra h; push Not at h; exact hT (funext h)
  obtain ⟨j, hj⟩ : ∃ j, U j ≠ 0 := by by_contra h; push Not at h; exact hU (funext h)
  intro hTU
  have hval := congr_fun hTU (fun s => finProdFinEquiv (i s, j s))
  simp only [tensorProd, Equiv.symm_apply_apply, Pi.zero_apply] at hval
  exact mul_ne_zero hi hj hval

lemma c47_diagonal_ne_zero {N q : ℕ} (hq : 1 ≤ q) : diagonal N q ≠ 0 := by
  intro h
  have hq0 : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  have h0 : diagonal N q (fun _ => ⟨0, hq0⟩) = 0 := congrFun h _
  simp only [diagonal, implies_true, ↓reduceIte] at h0
  exact one_ne_zero h0

lemma c47_tensorPowN_ne_zero {N : ℕ} {dim : Fin N → ℕ} {T : Tensor N dim}
    (hT : T ≠ 0) (m : ℕ) : tensorPowN T m ≠ 0 := by
  induction m with
  | zero => exact c47_diagonal_ne_zero (le_refl 1)
  | succ k ih => exact c46_tensorProd_ne_zero ih hT

lemma c47_cutEntropy_le_log_cutRank {N : ℕ} {dim : Fin N → ℕ}
    (T : Tensor N dim) (hT : T ≠ 0) (L : Finset (Fin N)) :
    cutEntropy T L ≤ Real.log (cutRank T L : ℝ) / Real.log 2 := by
  let M := flattening T L
  let W : Submodule ℂ (((s : L) → Fin (dim s.1)) → ℂ) := LinearMap.range M.mulVecLin
  let b := Module.finBasis ℂ W
  have hmem : ∀ v : ((s : L) → Fin (dim s.1)) → ℂ, (reducedDensityMatrix T L).mulVec v ∈ W := by
    intro v
    let s : ℂ := (Real.sqrt (tensorNormSq T) : ℂ)
    refine ⟨fun j => ∑ a₂, (1 / s) * star (M a₂ j / s) * v a₂, ?_⟩
    funext a₁
    change (M.mulVec (fun j => ∑ a₂, (1 / s) * star (M a₂ j / s) * v a₂)) a₁ =
      ((reducedDensityMatrix T L).mulVec v) a₁
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    change (∑ j, M a₁ j * ((1 / s) * star (M a₂ j / s) * v a₂)) =
      (∑ j, (M a₁ j / s) * star (M a₂ j / s)) * v a₂
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hspan : ∀ v : ((s : L) → Fin (dim s.1)) → ℂ,
      ∃ c : Fin (Module.finrank ℂ W) → ℂ,
        (∑ k : Fin (Module.finrank ℂ W), c k • (b k : ((s : L) → Fin (dim s.1)) → ℂ)) =
          (reducedDensityMatrix T L).mulVec v := by
    intro v
    let y : W := ⟨(reducedDensityMatrix T L).mulVec v, hmem v⟩
    refine ⟨fun k => b.repr y k, ?_⟩
    have h1 := congrArg (Subtype.val : W → _) (b.sum_repr y)
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h1
  exact c3_cutEntropy_le_log_of_range_span T hT L
    (fun k => (b k : ((s : L) → Fin (dim s.1)) → ℂ)) hspan

lemma c47_croftonEntropyRd_le_cutRankBoundRd {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) :
    croftonEntropyRd x dirs μ T ≤ cutRankBoundRd x dirs μ T := by
  unfold croftonEntropyRd cutRankBoundRd
  refine Finset.sum_le_sum fun L _ => ?_
  exact mul_le_mul_of_nonneg_left (c47_cutEntropy_le_log_cutRank T hT L)
    (c42_croftonWeightRd_nonneg x dirs μ hμ L)

lemma c47_croftonPriceRd_le_cutRankBoundRd {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) :
    croftonSupRd x dirs μ T ≤ cutRankBoundRd x dirs μ T := by
  unfold croftonSupRd
  refine csSup_le ?_ ?_
  · refine ⟨croftonEntropyRd x dirs μ T, fun _ => (1 : Matrix _ _ ℂ),
      fun _ => isUnit_one, ?_⟩
    rw [c24_localFilterAct_id_clean]
  · rintro r ⟨A, hA, rfl⟩
    have hAT : localFilterAct A T ≠ 0 := c46_localFilterAct_ne_zero_of_isUnit A hA hT
    exact (c47_croftonEntropyRd_le_cutRankBoundRd x dirs μ hμ hAT).trans
      (c45_cutRankBoundRd_localFilterAct_le x dirs μ hμ A T hAT)

lemma c47_croftonEntropyRd_le_croftonPriceRd {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) :
    croftonEntropyRd x dirs μ T ≤ croftonSupRd x dirs μ T := by
  unfold croftonSupRd
  refine le_csSup ?_ ?_
  · refine ⟨cutRankBoundRd x dirs μ T, ?_⟩
    rintro r ⟨A, hA, rfl⟩
    have hAT : localFilterAct A T ≠ 0 := c46_localFilterAct_ne_zero_of_isUnit A hA hT
    exact (c47_croftonEntropyRd_le_cutRankBoundRd x dirs μ hμ hAT).trans
      (c45_cutRankBoundRd_localFilterAct_le x dirs μ hμ A T hAT)
  · refine ⟨fun _ => (1 : Matrix _ _ ℂ), fun _ => isUnit_one, ?_⟩
    rw [c24_localFilterAct_id_clean]

lemma c47_regCroftonPriceRd_le_cutRankBoundRd {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {dim : Fin N → ℕ} {T : Tensor N dim} (hT : T ≠ 0) :
    regCroftonSupRd x dirs μ T ≤ cutRankBoundRd x dirs μ T := by
  refine le_of_tendsto (c44_regCroftonPriceRd_tendsto x dirs μ hμ hT) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hpow_ne : tensorPowN T m ≠ 0 := c47_tensorPowN_ne_zero hT m
  have hle := c47_croftonPriceRd_le_cutRankBoundRd x dirs μ hμ hpow_ne
  rw [c46_cutRankBoundRd_tensorPowN x dirs μ hμ hT m, mul_comm (m : ℝ)] at hle
  exact (div_le_iff₀ hm_pos).mpr hle

lemma c47_regCroftonPriceRd_add_of_rank_tight {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {d₁ d₂ : Fin N → ℕ} {T : Tensor N d₁} {U : Tensor N d₂}
    (hT : T ≠ 0) (hU : U ≠ 0)
    (hT_tight : regCroftonSupRd x dirs μ T = cutRankBoundRd x dirs μ T)
    (hU_tight : regCroftonSupRd x dirs μ U = cutRankBoundRd x dirs μ U) :
    regCroftonSupRd x dirs μ (tensorProd T U) =
      regCroftonSupRd x dirs μ T + regCroftonSupRd x dirs μ U := by
  have hlo := c44_regCroftonPriceRd_superadd x dirs μ hμ hT hU
  have hhi := c47_regCroftonPriceRd_le_cutRankBoundRd x dirs μ hμ (c46_tensorProd_ne_zero hT hU)
  rw [c45_cutRankBoundRd_tensorProd x dirs μ hT hU] at hhi
  linarith

lemma c47_croftonPriceRd_diagonal {N d : ℕ}
    (x : Fin N → (Fin d → ℝ)) (dirs : Finset (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (hμ : ∀ u ∈ dirs, 0 ≤ μ u) {q : ℕ} (hq : 1 ≤ q) :
    croftonSupRd x dirs μ (diagonal N q) =
      (∑ L : Finset (Fin N), croftonWeightRd x dirs μ L) * (Real.log (q : ℝ) / Real.log 2) ∧
    regCroftonSupRd x dirs μ (diagonal N q) =
      (∑ L : Finset (Fin N), croftonWeightRd x dirs μ L) * (Real.log (q : ℝ) / Real.log 2) := by
  have hne : diagonal N q ≠ 0 := c47_diagonal_ne_zero hq
  have h1 := c46_croftonEntropyRd_diagonal x dirs μ hq
  have h2 := c47_croftonEntropyRd_le_croftonPriceRd x dirs μ hμ hne
  have h3 := c44_croftonPriceRd_le_reg x dirs μ hμ hne
  have h4 := c47_regCroftonPriceRd_le_cutRankBoundRd x dirs μ hμ hne
  have h5 := c45_cutRankBoundRd_diagonal_le x dirs μ hμ hq
  exact ⟨by linarith, by linarith⟩

theorem qte_general_Rd_reg_additive {N d : ℕ}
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
  refine ⟨?_, ?_, ?_, ?_, ?_, c42_croftonWeightRd_unitSquare_total_perimeter⟩
  · intro dim T hT
    exact ⟨c44_regCroftonPriceRd_tendsto x dirs μ hμ hT,
      c47_regCroftonPriceRd_le_cutRankBoundRd x dirs μ hμ hT,
      c44_regCroftonPriceRd_pow_all x dirs μ hμ hT⟩
  · intro d₁ d₂ T U hT hU
    exact c44_regCroftonPriceRd_superadd x dirs μ hμ hT hU
  · intro d₁ d₂ T U hT hU hTt hUt
    exact c47_regCroftonPriceRd_add_of_rank_tight x dirs μ hμ hT hU hTt hUt
  · intro d₁ d₂ T U hT hU hTt hUt
    exact c44_regCroftonPriceRd_add_of_dim_tight x dirs μ hμ hT hU hTt hUt
  · intro q hq
    exact c47_croftonPriceRd_diagonal x dirs μ hμ hq

lemma c48_bmixI_ne_zero : BmixI ≠ 0 := by
  intro h
  have h0 : BmixI (fun _ => (0 : Fin 2)) = 0 := congrFun h (fun _ => 0)
  simp only [BmixI, and_self, ↓reduceIte, mul_one] at h0
  have hre : ((1 : ℂ) + Complex.I).re = (0 : ℂ).re := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.I_re, Complex.zero_re] at hre
  linarith

def c48_fin4Equiv : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun p i := match i.val with
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2.1
    | _ => p.2.2.2
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c, d⟩
    rfl

lemma c48_norm_one_add_I_sq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
  have h1 : (1 + Complex.I : ℂ) ^ 2 = (2 : ℂ) * Complex.I := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have h2 : ‖(1 + Complex.I : ℂ) ^ 2‖ = ‖(2 : ℂ) * Complex.I‖ := congrArg norm h1
  rw [norm_pow, norm_mul, Complex.norm_I] at h2
  simpa using h2

lemma c48_norm_bmixI_term (P Q : Prop) [Decidable P] [Decidable Q] :
    ‖(if P then (1 : ℂ) else 0) + Complex.I * (if Q then (1 : ℂ) else 0)‖ ^ 2 =
      (if P then (1 : ℝ) else 0) + (if Q then (1 : ℝ) else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;>
    simp only [hP, hQ, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      c48_norm_one_add_I_sq, Complex.norm_I, norm_one, norm_zero] <;> norm_num

lemma c48_bmixI_normSq : tensorNormSq BmixI = 8 := by
  unfold tensorNormSq
  rw [Fintype.sum_equiv c48_fin4Equiv _
    (fun p => ‖BmixI (c48_fin4Equiv.symm p)‖ ^ 2)
    (fun x => by simp only [Equiv.symm_apply_apply])]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, BmixI, c48_fin4Equiv,
    Equiv.coe_fn_symm_mk, c48_norm_bmixI_term]
  norm_num

lemma c48_log5_div_log2_lt : Real.log 5 / Real.log 2 < (237 : ℝ) / 100 := by
  have h2 := c8_log_two_bounds
  have hlog5 : Real.log 5 = Real.log ((5 : ℝ) / 4) + 2 * Real.log 2 := by
    have h5 : (5 : ℝ) = ((5 : ℝ) / 4) * (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h5, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h54 : Real.log ((5 : ℝ) / 4) ≤ (1 : ℝ) / 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (5 : ℝ) / 4)
    linarith
  rw [div_lt_iff₀ (by linarith [h2.1])]
  linarith [h2.1, hlog5, h54]

lemma c48_log3_div_log2_gt : (84 : ℝ) / 53 < Real.log 3 / Real.log 2 := by
  have hpow : ((2 : ℝ) ^ (84 : ℕ)) < ((3 : ℝ) ^ (53 : ℕ)) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) h2]
  push_cast at hlog
  linarith

lemma c48_bmixI_numeric_lower :
    (221 : ℝ) / 100 <
      (1 - Real.sqrt 2 / 2) * (1 + 1 + 1 + 1) +
        (Real.sqrt 2 - 1) *
          ((3 - (5 : ℝ) / 8 * (Real.log 5 / Real.log 2)) +
           (3 - (5 : ℝ) / 8 * (Real.log 5 / Real.log 2))) := by
  have hs := c7_sqrt_two_bounds
  have hl := c48_log5_div_log2_lt
  have hs1 : (0 : ℝ) < Real.sqrt 2 - 1 := by linarith [hs.1]
  have hmul : (Real.sqrt 2 - 1) * (Real.log 5 / Real.log 2) <
      (Real.sqrt 2 - 1) * ((237 : ℝ) / 100) :=
    mul_lt_mul_of_pos_left hl hs1
  linarith [hs.1, hs.2, hmul]

lemma c48_bmixI_phase_sensitivity_of_cuts
    (hsing : ∀ k : Fin 4, cutEntropy BmixI ({k} : Finset (Fin 4)) = 1)
    (hp01 : cutEntropy BmixI ({0, 1} : Finset (Fin 4)) =
      3 - (5 : ℝ) / 8 * (Real.log 5 / Real.log 2))
    (hp12 : cutEntropy BmixI ({1, 2} : Finset (Fin 4)) =
      3 - (5 : ℝ) / 8 * (Real.log 5 / Real.log 2)) :
    squareCroftonSup Bmix < squareCroftonSup BmixI := by
  have hub : squareCroftonSup Bmix ≤ (221 : ℝ) / 100 := qte_bmix_single_copy_upper
  have hlb : squareCroftonEntropy BmixI ≤ squareCroftonSup BmixI :=
    c24_squareCroftonEntropy_le_squareCroftonPrice BmixI c48_bmixI_ne_zero
  have hent : squareCroftonEntropy BmixI =
      (1 - Real.sqrt 2 / 2) * (1 + 1 + 1 + 1) +
        (Real.sqrt 2 - 1) *
          ((3 - (5 : ℝ) / 8 * (Real.log 5 / Real.log 2)) +
           (3 - (5 : ℝ) / 8 * (Real.log 5 / Real.log 2))) := by
    simp only [squareCroftonEntropy, hsing, hp01, hp12]
  linarith [hub, hlb, hent, c48_bmixI_numeric_lower]

def c48_catDiag (i : Fin (2 * 2)) : ℂ :=
  match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 3
  | _ => 1

noncomputable def c48_catDiagInv (i : Fin (2 * 2)) : ℂ :=
  match i.val with
  | 0 => (2 : ℂ)⁻¹
  | 1 => (3 : ℂ)⁻¹
  | 2 => (3 : ℂ)⁻¹
  | _ => 1

def c48_catFilter : (s : Fin 4) → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ :=
  fun _ => Matrix.diagonal c48_catDiag

lemma c48_catFilter_invertible : localInvertible c48_catFilter := by
  intro _
  refine isUnit_iff_exists.mpr ⟨Matrix.diagonal c48_catDiagInv, ?_, ?_⟩
  · simp only [c48_catFilter, Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin (2 * 2) => c48_catDiag i * c48_catDiagInv i) = fun _ => (1 : ℂ) := by
      funext i
      fin_cases i <;> norm_num [c48_catDiag, c48_catDiagInv]
    rw [h, Matrix.diagonal_one]
  · simp only [c48_catFilter, Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin (2 * 2) => c48_catDiagInv i * c48_catDiag i) = fun _ => (1 : ℂ) := by
      funext i
      fin_cases i <;> norm_num [c48_catDiag, c48_catDiagInv]
    rw [h, Matrix.diagonal_one]

lemma c48_entropy_half_pair :
    -(((1 : ℝ) / 2) * Real.log ((1 : ℝ) / 2) / Real.log 2 +
      ((1 : ℝ) / 2) * Real.log ((1 : ℝ) / 2) / Real.log 2) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h12 : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hterm : ((1 : ℝ) / 2) * Real.log ((1 : ℝ) / 2) / Real.log 2 = -((1 : ℝ) / 2) := by
    rw [h12, div_eq_iff hlog2]
    ring
  rw [hterm]
  ring

lemma c48_entropy_five_eighths :
    -(((5 : ℝ) / 8) * Real.log ((5 : ℝ) / 8) / Real.log 2 +
      ((1 : ℝ) / 8) * Real.log ((1 : ℝ) / 8) / Real.log 2 +
      ((1 : ℝ) / 8) * Real.log ((1 : ℝ) / 8) / Real.log 2 +
      ((1 : ℝ) / 8) * Real.log ((1 : ℝ) / 8) / Real.log 2) =
    3 - (5 : ℝ) / 8 * (Real.log 5 / Real.log 2) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have h58 : Real.log ((5 : ℝ) / 8) = Real.log 5 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), hlog8]
  have h18 : Real.log ((1 : ℝ) / 8) = -(3 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, hlog8]
  have ht1 : ((5 : ℝ) / 8) * Real.log ((5 : ℝ) / 8) / Real.log 2 =
      (5 : ℝ) / 8 * (Real.log 5 / Real.log 2) - (15 : ℝ) / 8 := by
    rw [h58, div_eq_iff hlog2]
    have hmul : (Real.log 5 / Real.log 2) * Real.log 2 = Real.log 5 :=
      div_mul_cancel₀ (Real.log 5) hlog2
    calc ((5 : ℝ) / 8) * (Real.log 5 - 3 * Real.log 2)
        = (5 : ℝ) / 8 * ((Real.log 5 / Real.log 2) * Real.log 2) - (15 : ℝ) / 8 * Real.log 2 := by
            rw [hmul]; ring
      _ = ((5 : ℝ) / 8 * (Real.log 5 / Real.log 2) - (15 : ℝ) / 8) * Real.log 2 := by ring
  have ht2 : ((1 : ℝ) / 8) * Real.log ((1 : ℝ) / 8) / Real.log 2 = -((3 : ℝ) / 8) := by
    rw [h18, div_eq_iff hlog2]
    ring
  rw [ht1, ht2]
  ring

lemma c48_w4_plus_bmix_numeric_upper :
    (1 - Real.sqrt 2 / 2) *
        (4 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2))) +
      (Real.sqrt 2 - 1) * (1 + 1) + (221 : ℝ) / 100 < (399 : ℝ) / 100 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs_lt : Real.sqrt 2 < (1415 : ℝ) / 1000 := by nlinarith
  have hpos : (0 : ℝ) < 1 - Real.sqrt 2 / 2 := by linarith
  have hmul : (84 : ℝ) / 53 - (42 : ℝ) / 53 * Real.sqrt 2 <
      (1 - Real.sqrt 2 / 2) * (Real.log 3 / Real.log 2) := by
    have h := mul_lt_mul_of_pos_left c48_log3_div_log2_gt hpos
    linarith
  have hexp :
      (1 - Real.sqrt 2 / 2) * (4 * (2 - (3 : ℝ) / 4 * (Real.log 3 / Real.log 2))) +
        (Real.sqrt 2 - 1) * (1 + 1) =
      6 - 2 * Real.sqrt 2 - 3 * ((1 - Real.sqrt 2 / 2) * (Real.log 3 / Real.log 2)) := by
    ring
  linarith [hexp, hs_lt, hmul]

noncomputable def c48_halfSqrt2 : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

lemma c48_halfSqrt2_sq : c48_halfSqrt2 ^ 2 = (1 : ℂ) / 2 := by
  unfold c48_halfSqrt2
  rw [sq, ← Complex.ofReal_mul]
  have hr : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2) = (1 : ℝ) / 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  rw [hr]
  push_cast
  rfl

noncomputable def c48_bmixI_pairMat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then (3 : ℂ) / 8
    else if i = 0 ∧ j = 3 then (2 : ℂ) / 8
    else if i = 3 ∧ j = 0 then (2 : ℂ) / 8
    else if i = 3 ∧ j = 3 then (3 : ℂ) / 8
    else if i = 1 ∧ j = 1 then (1 : ℂ) / 8
    else if i = 2 ∧ j = 2 then (1 : ℂ) / 8
    else 0

noncomputable def c48_bmixI_pairEig (i : Fin 4) : ℝ :=
  if i = 0 then (5 : ℝ) / 8 else (1 : ℝ) / 8

noncomputable def c48_hadamard03 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then c48_halfSqrt2
    else if i = 0 ∧ j = 3 then c48_halfSqrt2
    else if i = 3 ∧ j = 0 then c48_halfSqrt2
    else if i = 3 ∧ j = 3 then -c48_halfSqrt2
    else if i = 1 ∧ j = 1 then 1
    else if i = 2 ∧ j = 2 then 1
    else 0

lemma c48_hadamard03_conjTranspose : c48_hadamard03.conjTranspose = c48_hadamard03 := by
  ext i j
  simp only [Matrix.conjTranspose_apply, c48_hadamard03, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [c48_halfSqrt2]

lemma c48_hadamard03_mul_self : c48_hadamard03 * c48_hadamard03 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [c48_hadamard03] <;>
    ring_nf <;>
    (try rw [c48_halfSqrt2_sq]) <;>
    norm_num

lemma c48_bmixI_pairMat_conj :
    c48_hadamard03 * (c48_bmixI_pairMat * c48_hadamard03) =
      Matrix.diagonal (fun i : Fin 4 => (c48_bmixI_pairEig i : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [c48_hadamard03, c48_bmixI_pairMat, c48_bmixI_pairEig] <;>
    ring_nf <;>
    (try rw [c48_halfSqrt2_sq]) <;>
    norm_num

lemma c49_reindex_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

lemma c49_bmixI_rdm_eq (L : Finset (Fin 4))
    (a₁ a₂ : (s : L) → Fin 2) :
    reducedDensityMatrix BmixI L a₁ a₂ =
      (∑ b : (s : {s : Fin 4 // s ∉ L}) → Fin 2,
        BmixI (combineIdx L a₁ b) * star (BmixI (combineIdx L a₂ b))) / (8 : ℂ) := by
  unfold reducedDensityMatrix normalizeTensor
  rw [c48_bmixI_normSq, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsq : ((Real.sqrt 8 : ℝ) : ℂ) * ((Real.sqrt 8 : ℝ) : ℂ) = (8 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, hsq]

lemma c49_halfId_entropy_of_equiv
    {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (e : α ≃ Fin 2)
    (hdiag : A = Matrix.diagonal (fun _ => ((1 / 2 : ℝ) : ℂ))) :
    (-∑ i : α, hA.eigenvalues i * Real.log (hA.eigenvalues i) / Real.log 2) = 1 := by
  rw [c3_cutEntropy_diagonal_matrix hA (fun _ => (1 / 2 : ℝ)) hdiag]
  rw [Fintype.sum_equiv e (fun _ => (1 / 2 : ℝ) * Real.log (1 / 2) / Real.log 2)
        (fun _ => (1 / 2 : ℝ) * Real.log (1 / 2) / Real.log 2) (fun _ => rfl)]
  rw [Fin.sum_univ_two]
  exact c48_entropy_half_pair

lemma c49_bmixI_pair_entropy_of_reindex
    {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (e : α ≃ Fin 4)
    (hre : A = Matrix.reindex e.symm e.symm c48_bmixI_pairMat) :
    (-∑ i : α, hA.eigenvalues i * Real.log (hA.eigenvalues i) / Real.log 2) =
      3 - (5 : ℝ) / 8 * (Real.log 5 / Real.log 2) := by
  let U : Matrix α α ℂ := Matrix.reindex e.symm e.symm c48_hadamard03
  have hU_ct : U.conjTranspose = U := by
    ext x y
    simp only [U, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]
    simpa only [Matrix.conjTranspose_apply] using
      congrFun (congrFun c48_hadamard03_conjTranspose (e x)) (e y)
  have hU_sq : U * U = 1 := by
    show Matrix.reindex e.symm e.symm c48_hadamard03 *
      Matrix.reindex e.symm e.symm c48_hadamard03 = 1
    rw [c49_reindex_mul, c48_hadamard03_mul_self]
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.symm_symm, Equiv.apply_eq_iff_eq]
  have hU1 : U.conjTranspose * U = 1 := by rw [hU_ct, hU_sq]
  have hU2 : U * U.conjTranspose = 1 := by rw [hU_ct, hU_sq]
  have hdiag : U.conjTranspose * A * U =
      Matrix.diagonal (fun x : α => (c48_bmixI_pairEig (e x) : ℂ)) := by
    rw [hU_ct, hre, Matrix.mul_assoc]
    show Matrix.reindex e.symm e.symm c48_hadamard03 *
        (Matrix.reindex e.symm e.symm c48_bmixI_pairMat *
         Matrix.reindex e.symm e.symm c48_hadamard03) = _
    rw [c49_reindex_mul, c49_reindex_mul, c48_bmixI_pairMat_conj]
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
      Equiv.symm_symm, Equiv.apply_eq_iff_eq]
  rw [← c9_hermitian_entropy_conj_unitary A U hA hU1 hU2]
  rw [c3_cutEntropy_diagonal_matrix (c9_hermitian_conj_unitary_isHermitian A U hA)
        (fun x : α => c48_bmixI_pairEig (e x)) hdiag]
  rw [Fintype.sum_equiv e
        (fun x : α => c48_bmixI_pairEig (e x) * Real.log (c48_bmixI_pairEig (e x)) / Real.log 2)
        (fun i : Fin 4 => c48_bmixI_pairEig i * Real.log (c48_bmixI_pairEig i) / Real.log 2)
        (fun _ => rfl)]
  rw [Fin.sum_univ_four]
  simp only [c48_bmixI_pairEig, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  exact c48_entropy_five_eighths

lemma c49_bmixI_swap_mul_star (p₁ q₁ p₂ q₂ : Prop)
    [Decidable p₁] [Decidable q₁] [Decidable p₂] [Decidable q₂] :
    ((if q₁ then (1 : ℂ) else 0) + Complex.I * (if p₁ then 1 else 0)) *
      star ((if q₂ then (1 : ℂ) else 0) + Complex.I * (if p₂ then 1 else 0)) =
    star (((if p₁ then (1 : ℂ) else 0) + Complex.I * (if q₁ then 1 else 0)) *
      star ((if p₂ then (1 : ℂ) else 0) + Complex.I * (if q₂ then 1 else 0))) := by
  have hstar : ∀ (p : Prop) [Decidable p],
      star (if p then (1 : ℂ) else 0) = if p then (1 : ℂ) else 0 := fun p _ => by
    by_cases hp : p
    · simp only [hp, ↓reduceIte, star_one]
    · simp only [hp, ↓reduceIte, star_zero]
  rw [star_mul', star_star, star_add, star_add, star_mul', star_mul',
    hstar p₁, hstar q₁, hstar p₂, hstar q₂, Complex.star_def, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma c49_bmixI_sing_sum (a₁ a₂ : Fin 2) :
    (∑ p : Fin 2 × Fin 2 × Fin 2,
      ((if a₁ = p.1 ∧ p.2.1 = p.2.2 then (1 : ℂ) else 0) +
        Complex.I * (if p.1 = p.2.1 ∧ p.2.2 = a₁ then 1 else 0)) *
      star ((if a₂ = p.1 ∧ p.2.1 = p.2.2 then (1 : ℂ) else 0) +
        Complex.I * (if p.1 = p.2.1 ∧ p.2.2 = a₂ then 1 else 0))) =
    if a₁ = a₂ then 4 else 0 := by
  fin_cases a₁ <;> fin_cases a₂ <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
      and_true, true_and, and_false, false_and, ↓reduceIte,
      mul_zero, add_zero, zero_add, zero_mul,
      star_add, star_mul', Complex.star_def, Complex.conj_I] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> norm_num

def c49_fin2Pair (a b : Fin 2) : Fin 4 :=
  ⟨2 * a.val + b.val, by omega⟩

lemma c49_bmixI_pair_sum (a₁ b₁ a₂ b₂ : Fin 2) :
    (∑ p : Fin 2 × Fin 2,
      ((if a₁ = b₁ ∧ p.1 = p.2 then (1 : ℂ) else 0) +
        Complex.I * (if b₁ = p.1 ∧ p.2 = a₁ then 1 else 0)) *
      star ((if a₂ = b₂ ∧ p.1 = p.2 then (1 : ℂ) else 0) +
        Complex.I * (if b₂ = p.1 ∧ p.2 = a₂ then 1 else 0))) / (8 : ℂ) =
    c48_bmixI_pairMat (c49_fin2Pair a₁ b₁) (c49_fin2Pair a₂ b₂) := by
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, c48_bmixI_pairMat, Matrix.of_apply,
      c49_fin2Pair, Fin.isValue, Fin.reduceEq,
      and_true, true_and, and_false, ↓reduceIte,
      mul_zero, mul_one, add_zero, zero_add,
      star_add, star_mul', Complex.star_def, Complex.conj_I] <;>
    (try norm_num [Fin.ext_iff]) <;>
    (try ring_nf) <;>
    (try simp only [Complex.I_sq]) <;>
    ring

def c49_singEquiv (k : Fin 4) :
    ((s : ({k} : Finset (Fin 4))) → Fin 2) ≃ Fin 2 where
  toFun a := a ⟨k, Finset.mem_singleton_self k⟩
  invFun x _ := x
  left_inv a := by
    funext ⟨s, hs⟩
    have hsk : s = k := Finset.mem_singleton.mp hs
    subst hsk; rfl
  right_inv _ := rfl

def c49_singCompEquiv (k : Fin 4) :
    ((s : {s : Fin 4 // s ∉ ({k} : Finset (Fin 4))}) → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun b :=
    (b ⟨k + 1, by fin_cases k <;> decide⟩,
     b ⟨k + 2, by fin_cases k <;> decide⟩,
     b ⟨k + 3, by fin_cases k <;> decide⟩)
  invFun p s :=
    if s.1 = k + 1 then p.1 else if s.1 = k + 2 then p.2.1 else p.2.2
  left_inv b := by
    funext ⟨s, hs⟩
    fin_cases k <;> fin_cases s <;>
      first | (exfalso; exact hs (by decide)) | simp_all
  right_inv p := by
    rcases p with ⟨x1, x2, x3⟩
    fin_cases k <;> rfl

lemma c49_bmixI_rdm_singleton (k : Fin 4) :
    reducedDensityMatrix BmixI ({k} : Finset (Fin 4)) =
      Matrix.diagonal (fun _ => ((1 / 2 : ℝ) : ℂ)) := by
  ext a₁ a₂
  rw [c49_bmixI_rdm_eq, Matrix.diagonal_apply]
  have hsum := Fintype.sum_equiv (c49_singCompEquiv k).symm
    (fun p : Fin 2 × Fin 2 × Fin 2 =>
      BmixI (combineIdx {k} a₁ ((c49_singCompEquiv k).symm p)) *
      star (BmixI (combineIdx {k} a₂ ((c49_singCompEquiv k).symm p))))
    (fun b => BmixI (combineIdx {k} a₁ b) * star (BmixI (combineIdx {k} a₂ b)))
    (fun _ => rfl)
  rw [← hsum]
  have heq : (a₁ = a₂) ↔ (c49_singEquiv k a₁ = c49_singEquiv k a₂) :=
    (c49_singEquiv k).apply_eq_iff_eq.symm
  have hcore : (∑ p : Fin 2 × Fin 2 × Fin 2,
      BmixI (combineIdx ({k} : Finset (Fin 4)) a₁ ((c49_singCompEquiv k).symm p)) *
      star (BmixI (combineIdx ({k} : Finset (Fin 4)) a₂ ((c49_singCompEquiv k).symm p)))) =
      if c49_singEquiv k a₁ = c49_singEquiv k a₂ then 4 else 0 := by
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · have h0 (a : (s : ({0} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({0} : Finset (Fin 4)) a ((c49_singCompEquiv 0).symm p) : Fin 4 → Fin 2) 0 = c49_singEquiv 0 a := by
        simp [combineIdx, c49_singEquiv]
      have h1 (a : (s : ({0} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({0} : Finset (Fin 4)) a ((c49_singCompEquiv 0).symm p) : Fin 4 → Fin 2) 1 = p.1 := by
        simp [combineIdx, c49_singCompEquiv]
      have h2 (a : (s : ({0} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({0} : Finset (Fin 4)) a ((c49_singCompEquiv 0).symm p) : Fin 4 → Fin 2) 2 = p.2.1 := by
        simp [combineIdx, c49_singCompEquiv]
      have h3 (a : (s : ({0} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({0} : Finset (Fin 4)) a ((c49_singCompEquiv 0).symm p) : Fin 4 → Fin 2) 3 = p.2.2 := by
        simp [combineIdx, c49_singCompEquiv]
      simpa only [BmixI, h0, h1, h2, h3] using
        c49_bmixI_sing_sum (c49_singEquiv 0 a₁) (c49_singEquiv 0 a₂)
    · have h0 (a : (s : ({1} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({1} : Finset (Fin 4)) a ((c49_singCompEquiv 1).symm p) : Fin 4 → Fin 2) 0 = p.2.2 := by
        simp [combineIdx, c49_singCompEquiv]
      have h1 (a : (s : ({1} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({1} : Finset (Fin 4)) a ((c49_singCompEquiv 1).symm p) : Fin 4 → Fin 2) 1 = c49_singEquiv 1 a := by
        simp [combineIdx, c49_singEquiv]
      have h2 (a : (s : ({1} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({1} : Finset (Fin 4)) a ((c49_singCompEquiv 1).symm p) : Fin 4 → Fin 2) 2 = p.1 := by
        simp [combineIdx, c49_singCompEquiv]
      have h3 (a : (s : ({1} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({1} : Finset (Fin 4)) a ((c49_singCompEquiv 1).symm p) : Fin 4 → Fin 2) 3 = p.2.1 := by
        simp [combineIdx, c49_singCompEquiv]
      have hterm : ∀ p : Fin 2 × Fin 2 × Fin 2,
          BmixI (combineIdx ({1} : Finset (Fin 4)) a₁ ((c49_singCompEquiv 1).symm p)) *
          star (BmixI (combineIdx ({1} : Finset (Fin 4)) a₂ ((c49_singCompEquiv 1).symm p))) =
          star (((if c49_singEquiv 1 a₁ = p.1 ∧ p.2.1 = p.2.2 then (1 : ℂ) else 0) +
            Complex.I * (if p.1 = p.2.1 ∧ p.2.2 = c49_singEquiv 1 a₁ then 1 else 0)) *
          star ((if c49_singEquiv 1 a₂ = p.1 ∧ p.2.1 = p.2.2 then (1 : ℂ) else 0) +
            Complex.I * (if p.1 = p.2.1 ∧ p.2.2 = c49_singEquiv 1 a₂ then 1 else 0))) := fun p => by
        have hq (x : Fin 2) : (p.2.2 = x ∧ p.1 = p.2.1) ↔ (p.1 = p.2.1 ∧ p.2.2 = x) := and_comm
        simp only [BmixI, h0, h1, h2, h3, hq]
        exact c49_bmixI_swap_mul_star
          (c49_singEquiv 1 a₁ = p.1 ∧ p.2.1 = p.2.2) (p.1 = p.2.1 ∧ p.2.2 = c49_singEquiv 1 a₁)
          (c49_singEquiv 1 a₂ = p.1 ∧ p.2.1 = p.2.2) (p.1 = p.2.1 ∧ p.2.2 = c49_singEquiv 1 a₂)
      simp_rw [hterm, ← star_sum, c49_bmixI_sing_sum]
      split_ifs <;> simp only [star_zero, star_ofNat]
    · have h0 (a : (s : ({2} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({2} : Finset (Fin 4)) a ((c49_singCompEquiv 2).symm p) : Fin 4 → Fin 2) 0 = p.2.1 := by
        simp [combineIdx, c49_singCompEquiv]
      have h1 (a : (s : ({2} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({2} : Finset (Fin 4)) a ((c49_singCompEquiv 2).symm p) : Fin 4 → Fin 2) 1 = p.2.2 := by
        simp [combineIdx, c49_singCompEquiv]
      have h2 (a : (s : ({2} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({2} : Finset (Fin 4)) a ((c49_singCompEquiv 2).symm p) : Fin 4 → Fin 2) 2 = c49_singEquiv 2 a := by
        simp [combineIdx, c49_singEquiv]
      have h3 (a : (s : ({2} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({2} : Finset (Fin 4)) a ((c49_singCompEquiv 2).symm p) : Fin 4 → Fin 2) 3 = p.1 := by
        simp [combineIdx, c49_singCompEquiv]
      have hp (x : Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (p.2.1 = p.2.2 ∧ x = p.1) ↔ (x = p.1 ∧ p.2.1 = p.2.2) := and_comm
      have hq (x : Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (p.2.2 = x ∧ p.1 = p.2.1) ↔ (p.1 = p.2.1 ∧ p.2.2 = x) := and_comm
      simpa only [BmixI, h0, h1, h2, h3, hp, hq] using
        c49_bmixI_sing_sum (c49_singEquiv 2 a₁) (c49_singEquiv 2 a₂)
    · have h0 (a : (s : ({3} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({3} : Finset (Fin 4)) a ((c49_singCompEquiv 3).symm p) : Fin 4 → Fin 2) 0 = p.1 := by
        simp [combineIdx, c49_singCompEquiv]
      have h1 (a : (s : ({3} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({3} : Finset (Fin 4)) a ((c49_singCompEquiv 3).symm p) : Fin 4 → Fin 2) 1 = p.2.1 := by
        simp [combineIdx, c49_singCompEquiv]
      have h2 (a : (s : ({3} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({3} : Finset (Fin 4)) a ((c49_singCompEquiv 3).symm p) : Fin 4 → Fin 2) 2 = p.2.2 := by
        simp [combineIdx, c49_singCompEquiv]
      have h3 (a : (s : ({3} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2 × Fin 2) :
          (combineIdx ({3} : Finset (Fin 4)) a ((c49_singCompEquiv 3).symm p) : Fin 4 → Fin 2) 3 = c49_singEquiv 3 a := by
        simp [combineIdx, c49_singEquiv]
      have hterm : ∀ p : Fin 2 × Fin 2 × Fin 2,
          BmixI (combineIdx ({3} : Finset (Fin 4)) a₁ ((c49_singCompEquiv 3).symm p)) *
          star (BmixI (combineIdx ({3} : Finset (Fin 4)) a₂ ((c49_singCompEquiv 3).symm p))) =
          star (((if c49_singEquiv 3 a₁ = p.1 ∧ p.2.1 = p.2.2 then (1 : ℂ) else 0) +
            Complex.I * (if p.1 = p.2.1 ∧ p.2.2 = c49_singEquiv 3 a₁ then 1 else 0)) *
          star ((if c49_singEquiv 3 a₂ = p.1 ∧ p.2.1 = p.2.2 then (1 : ℂ) else 0) +
            Complex.I * (if p.1 = p.2.1 ∧ p.2.2 = c49_singEquiv 3 a₂ then 1 else 0))) := fun p => by
        have hp (x : Fin 2) : (p.2.1 = p.2.2 ∧ x = p.1) ↔ (x = p.1 ∧ p.2.1 = p.2.2) := and_comm
        simp only [BmixI, h0, h1, h2, h3, hp]
        exact c49_bmixI_swap_mul_star
          (c49_singEquiv 3 a₁ = p.1 ∧ p.2.1 = p.2.2) (p.1 = p.2.1 ∧ p.2.2 = c49_singEquiv 3 a₁)
          (c49_singEquiv 3 a₂ = p.1 ∧ p.2.1 = p.2.2) (p.1 = p.2.1 ∧ p.2.2 = c49_singEquiv 3 a₂)
      simp_rw [hterm, ← star_sum, c49_bmixI_sing_sum]
      split_ifs <;> simp only [star_zero, star_ofNat]
  rw [hcore]
  by_cases h : a₁ = a₂
  · simp only [h, ↓reduceIte]
    norm_num
  · have h' : c49_singEquiv k a₁ ≠ c49_singEquiv k a₂ := fun h'' => h (heq.mpr h'')
    simp only [h, h', ↓reduceIte]
    norm_num

lemma c49_bmixI_cutEntropy_singleton (k : Fin 4) :
    cutEntropy BmixI ({k} : Finset (Fin 4)) = 1 := by
  unfold cutEntropy
  exact c49_halfId_entropy_of_equiv _ _ (c49_singEquiv k) (c49_bmixI_rdm_singleton k)

def c49_pair01Equiv :
    ((s : ({0, 1} : Finset (Fin 4))) → Fin 2) ≃ Fin 4 where
  toFun a := c49_fin2Pair (a ⟨0, by decide⟩) (a ⟨1, by decide⟩)
  invFun i s := if s.1 = 0 then ⟨i.val / 2, by omega⟩ else ⟨i.val % 2, by omega⟩
  left_inv a := by
    funext ⟨s, hs⟩
    rcases Finset.mem_insert.mp hs with rfl | hs1
    · ext; simp only [c49_fin2Pair, ↓reduceIte]; omega
    · obtain rfl := Finset.mem_singleton.mp hs1
      ext; simp only [c49_fin2Pair, Fin.reduceEq, ↓reduceIte]; omega
  right_inv i := by ext; simp only [c49_fin2Pair, ↓reduceIte, Fin.reduceEq]; omega

def c49_pair01CompEquiv :
    ((s : {s : Fin 4 // s ∉ ({0, 1} : Finset (Fin 4))}) → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun b := (b ⟨2, by decide⟩, b ⟨3, by decide⟩)
  invFun p s := if s.1 = 2 then p.1 else p.2
  left_inv b := by
    funext ⟨s, hs⟩
    fin_cases s <;> first | (exfalso; exact hs (by decide)) | simp_all
  right_inv _ := rfl

lemma c49_bmixI_cutEntropy_pair01 :
    cutEntropy BmixI ({0, 1} : Finset (Fin 4)) =
      3 - (5 : ℝ) / 8 * (Real.log 5 / Real.log 2) := by
  unfold cutEntropy
  refine c49_bmixI_pair_entropy_of_reindex _ _ c49_pair01Equiv ?_
  ext a₁ a₂
  rw [c49_bmixI_rdm_eq]
  have hsum := Fintype.sum_equiv c49_pair01CompEquiv.symm
    (fun p : Fin 2 × Fin 2 =>
      BmixI (combineIdx {0, 1} a₁ (c49_pair01CompEquiv.symm p)) *
      star (BmixI (combineIdx {0, 1} a₂ (c49_pair01CompEquiv.symm p))))
    (fun b => BmixI (combineIdx {0, 1} a₁ b) * star (BmixI (combineIdx {0, 1} a₂ b)))
    (fun _ => rfl)
  rw [← hsum]
  simpa only [BmixI, combineIdx, c49_pair01CompEquiv, c49_pair01Equiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
    Fin.isValue, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_false, or_true,
    ↓reduceDIte, ↓reduceIte] using
    c49_bmixI_pair_sum (a₁ ⟨0, by decide⟩) (a₁ ⟨1, by decide⟩)
      (a₂ ⟨0, by decide⟩) (a₂ ⟨1, by decide⟩)

def c49_pair12Equiv :
    ((s : ({1, 2} : Finset (Fin 4))) → Fin 2) ≃ Fin 4 where
  toFun a := c49_fin2Pair (a ⟨1, by decide⟩) (a ⟨2, by decide⟩)
  invFun i s := if s.1 = 1 then ⟨i.val / 2, by omega⟩ else ⟨i.val % 2, by omega⟩
  left_inv a := by
    funext ⟨s, hs⟩
    rcases Finset.mem_insert.mp hs with rfl | hs1
    · ext; simp only [c49_fin2Pair, ↓reduceIte]; omega
    · obtain rfl := Finset.mem_singleton.mp hs1
      ext; simp only [c49_fin2Pair, Fin.reduceEq, ↓reduceIte]; omega
  right_inv i := by ext; simp only [c49_fin2Pair, ↓reduceIte, Fin.reduceEq]; omega

def c49_pair12CompEquiv :
    ((s : {s : Fin 4 // s ∉ ({1, 2} : Finset (Fin 4))}) → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun b := (b ⟨3, by decide⟩, b ⟨0, by decide⟩)
  invFun p s := if s.1 = 3 then p.1 else p.2
  left_inv b := by
    funext ⟨s, hs⟩
    fin_cases s <;> first | (exfalso; exact hs (by decide)) | simp_all
  right_inv _ := rfl

lemma c49_bmixI_pairMat_star (i j : Fin 4) :
    star (c48_bmixI_pairMat i j) = c48_bmixI_pairMat i j := by
  simp only [c48_bmixI_pairMat, Matrix.of_apply]
  split_ifs <;> simp only [star_div₀, star_ofNat, star_one, star_zero]

lemma c49_bmixI_cutEntropy_pair12 :
    cutEntropy BmixI ({1, 2} : Finset (Fin 4)) =
      3 - (5 : ℝ) / 8 * (Real.log 5 / Real.log 2) := by
  unfold cutEntropy
  refine c49_bmixI_pair_entropy_of_reindex _ _ c49_pair12Equiv ?_
  ext a₁ a₂
  rw [c49_bmixI_rdm_eq]
  have hsum := Fintype.sum_equiv c49_pair12CompEquiv.symm
    (fun p : Fin 2 × Fin 2 =>
      BmixI (combineIdx {1, 2} a₁ (c49_pair12CompEquiv.symm p)) *
      star (BmixI (combineIdx {1, 2} a₂ (c49_pair12CompEquiv.symm p))))
    (fun b => BmixI (combineIdx {1, 2} a₁ b) * star (BmixI (combineIdx {1, 2} a₂ b)))
    (fun _ => rfl)
  rw [← hsum]
  have h0 (a : (s : ({1, 2} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2) :
      (combineIdx ({1, 2} : Finset (Fin 4)) a (c49_pair12CompEquiv.symm p) : Fin 4 → Fin 2) 0 = p.2 := by
    simp [combineIdx, c49_pair12CompEquiv]
  have h1 (a : (s : ({1, 2} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2) :
      (combineIdx ({1, 2} : Finset (Fin 4)) a (c49_pair12CompEquiv.symm p) : Fin 4 → Fin 2) 1 = a ⟨1, by decide⟩ := by
    simp [combineIdx]
  have h2 (a : (s : ({1, 2} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2) :
      (combineIdx ({1, 2} : Finset (Fin 4)) a (c49_pair12CompEquiv.symm p) : Fin 4 → Fin 2) 2 = a ⟨2, by decide⟩ := by
    simp [combineIdx]
  have h3 (a : (s : ({1, 2} : Finset (Fin 4))) → Fin 2) (p : Fin 2 × Fin 2) :
      (combineIdx ({1, 2} : Finset (Fin 4)) a (c49_pair12CompEquiv.symm p) : Fin 4 → Fin 2) 3 = p.1 := by
    simp [combineIdx, c49_pair12CompEquiv]
  have hterm : ∀ p : Fin 2 × Fin 2,
      BmixI (combineIdx {1, 2} a₁ (c49_pair12CompEquiv.symm p)) *
      star (BmixI (combineIdx {1, 2} a₂ (c49_pair12CompEquiv.symm p))) =
      star (((if a₁ ⟨1, by decide⟩ = a₁ ⟨2, by decide⟩ ∧ p.1 = p.2 then (1 : ℂ) else 0) +
        Complex.I * (if a₁ ⟨2, by decide⟩ = p.1 ∧ p.2 = a₁ ⟨1, by decide⟩ then 1 else 0)) *
      star ((if a₂ ⟨1, by decide⟩ = a₂ ⟨2, by decide⟩ ∧ p.1 = p.2 then (1 : ℂ) else 0) +
        Complex.I * (if a₂ ⟨2, by decide⟩ = p.1 ∧ p.2 = a₂ ⟨1, by decide⟩ then 1 else 0))) := fun p => by
    have hq (x y : Fin 2) : (p.2 = x ∧ y = p.1) ↔ (y = p.1 ∧ p.2 = x) := and_comm
    simp only [BmixI, h0, h1, h2, h3, hq]
    exact c49_bmixI_swap_mul_star
      (a₁ ⟨1, by decide⟩ = a₁ ⟨2, by decide⟩ ∧ p.1 = p.2)
      (a₁ ⟨2, by decide⟩ = p.1 ∧ p.2 = a₁ ⟨1, by decide⟩)
      (a₂ ⟨1, by decide⟩ = a₂ ⟨2, by decide⟩ ∧ p.1 = p.2)
      (a₂ ⟨2, by decide⟩ = p.1 ∧ p.2 = a₂ ⟨1, by decide⟩)
  simp_rw [hterm, ← star_sum]
  have h8 : star (8 : ℂ) = (8 : ℂ) := star_ofNat 8
  rw [← h8, ← star_div₀]
  rw [c49_bmixI_pair_sum (a₁ ⟨1, by decide⟩) (a₁ ⟨2, by decide⟩)
        (a₂ ⟨1, by decide⟩) (a₂ ⟨2, by decide⟩)]
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    c49_pair12Equiv, Equiv.coe_fn_mk] using
    c49_bmixI_pairMat_star (c49_pair12Equiv a₁) (c49_pair12Equiv a₂)

theorem c49_bmixI_phase_sensitivity :
    squareCroftonSup Bmix < squareCroftonSup BmixI :=
  c48_bmixI_phase_sensitivity_of_cuts
    c49_bmixI_cutEntropy_singleton
    c49_bmixI_cutEntropy_pair01
    c49_bmixI_cutEntropy_pair12

lemma c50_neg_mul_log2_ge_of_pow {x l u : ℝ} (hl : 0 < l) (hlx : l ≤ x)
    (hxu : x ≤ u) (a b : ℕ) (hb : 0 < b) (h : u ^ b * (2 : ℝ) ^ a ≤ 1) :
    l * ((a : ℝ) / (b : ℝ)) ≤ -(x * Real.log x / Real.log 2) := by
  have hx : 0 < x := lt_of_lt_of_le hl hlx
  have hu : 0 < u := lt_of_lt_of_le hx hxu
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pow : (b : ℝ) * Real.log u + (a : ℝ) * Real.log 2 ≤ 0 := by
    have h1 : Real.log (u ^ b * (2 : ℝ) ^ a) ≤ Real.log 1 :=
      Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_one] at h1
    exact h1
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h_ab_le : (a : ℝ) / (b : ℝ) ≤ -(Real.log u / Real.log 2) := by
    have h3 : (a : ℝ) / (b : ℝ) * Real.log 2 ≤ -Real.log u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hbR]
      linarith
    have h4 : (a : ℝ) / (b : ℝ) ≤ (-Real.log u) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr h3
    rw [neg_div] at h4
    exact h4
  have h_lu : -(Real.log u / Real.log 2) ≤ -(Real.log x / Real.log 2) := by
    have hlog_le : Real.log x ≤ Real.log u := Real.log_le_log hx hxu
    have := div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2)
    linarith
  have h_nn : 0 ≤ (a : ℝ) / (b : ℝ) := by positivity
  have hmul : l * ((a : ℝ) / (b : ℝ)) ≤ x * (-(Real.log x / Real.log 2)) :=
    mul_le_mul hlx (le_trans h_ab_le h_lu) h_nn (le_of_lt hx)
  calc
    l * ((a : ℝ) / (b : ℝ)) ≤ x * (-(Real.log x / Real.log 2)) := hmul
    _ = -(x * Real.log x / Real.log 2) := by ring

lemma c50_sym2x2_orthog_diag (a b c : ℝ) (hc : c ≠ 0) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      U.conjTranspose * U = 1 ∧
      U * U.conjTranspose = 1 ∧
      U.conjTranspose * !![(a : ℂ), (c : ℂ); (c : ℂ), (b : ℂ)] * U =
        Matrix.diagonal ![((a + b + Real.sqrt ((a - b) ^ 2 + 4 * c ^ 2)) / 2 : ℂ),
                          ((a + b - Real.sqrt ((a - b) ^ 2 + 4 * c ^ 2)) / 2 : ℂ)] := by
  set D : ℝ := (a - b) ^ 2 + 4 * c ^ 2 with hD_def
  have hD_pos : 0 < D := by positivity
  set s : ℝ := Real.sqrt D with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
  have hs_sq : s ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
  have h_ab_lt : |a - b| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_ne_zero hc])
  have hp_nonneg : 0 ≤ (s + a - b) / (2 * s) :=
    div_nonneg (by linarith [neg_lt_of_abs_lt h_ab_lt]) (by positivity)
  have hm_nonneg : 0 ≤ (s - a + b) / (2 * s) :=
    div_nonneg (by linarith [lt_of_abs_lt h_ab_lt]) (by positivity)
  set u : ℝ := Real.sqrt ((s + a - b) / (2 * s)) with hu_def
  set sg : ℝ := if 0 ≤ c then 1 else -1 with hsg_def
  set v : ℝ := sg * Real.sqrt ((s - a + b) / (2 * s)) with hv_def
  have hu2 : u ^ 2 = (s + a - b) / (2 * s) := Real.sq_sqrt hp_nonneg
  have hsg2 : sg ^ 2 = 1 := by rw [hsg_def]; split_ifs <;> norm_num
  have hv2 : v ^ 2 = (s - a + b) / (2 * s) := by
    rw [hv_def, mul_pow, hsg2, one_mul, Real.sq_sqrt hm_nonneg]
  have huv_sum : u ^ 2 + v ^ 2 = 1 := by
    rw [hu2, hv2]; field_simp [hs_pos.ne']; ring
  have huv_diff : u ^ 2 - v ^ 2 = (a - b) / s := by
    rw [hu2, hv2]; field_simp [hs_pos.ne']; ring
  have huv_prod : u * v = c / s := by
    have hprod_sq : (u * v) ^ 2 = (c / s) ^ 2 := by
      rw [mul_pow, hu2, hv2]
      have hnum : (s + a - b) * (s - a + b) = 4 * c ^ 2 := by
        have : (s + a - b) * (s - a + b) = s ^ 2 - (a - b) ^ 2 := by ring
        linarith
      field_simp [hs_pos.ne']; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with h | h
    · exact h
    · exfalso
      have hsg_sign : 0 ≤ sg * c := by rw [hsg_def]; split_ifs <;> linarith
      have hmul_nn : 0 ≤ Real.sqrt ((s + a - b) / (2 * s)) * Real.sqrt ((s - a + b) / (2 * s)) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have huv_c : 0 ≤ (u * v) * (c / s) := by
        have : (u * v) * (c / s) = (sg * c) *
            (Real.sqrt ((s + a - b) / (2 * s)) * Real.sqrt ((s - a + b) / (2 * s))) / s := by
          rw [hu_def, hv_def]; ring
        rw [this]; exact div_nonneg (mul_nonneg hsg_sign hmul_nn) (le_of_lt hs_pos)
      rw [h] at huv_c
      nlinarith [sq_pos_of_ne_zero (div_ne_zero hc hs_pos.ne')]
  have h00 : a * u ^ 2 + b * v ^ 2 + 2 * c * (u * v) = (a + b + s) / 2 := by
    have : a * u ^ 2 + b * v ^ 2 = (a + b) / 2 * (u ^ 2 + v ^ 2) + (a - b) / 2 * (u ^ 2 - v ^ 2) := by ring
    rw [this, huv_sum, huv_diff, huv_prod]; field_simp [hs_pos.ne']; linarith
  have h11 : a * v ^ 2 + b * u ^ 2 - 2 * c * (u * v) = (a + b - s) / 2 := by
    have : a * v ^ 2 + b * u ^ 2 = (a + b) / 2 * (u ^ 2 + v ^ 2) - (a - b) / 2 * (u ^ 2 - v ^ 2) := by ring
    rw [this, huv_sum, huv_diff, huv_prod]; field_simp [hs_pos.ne']; linarith
  have h01 : -(a - b) * (u * v) + c * (u ^ 2 - v ^ 2) = 0 := by
    rw [huv_prod, huv_diff]; ring
  refine ⟨!![(u : ℂ), (-(v : ℂ)); (v : ℂ), (u : ℂ)], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, map_neg, Complex.conj_ofReal, Matrix.one_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
    · exact_mod_cast (by linarith : u * u + v * v = 1)
    · ring
    · ring
    · exact_mod_cast (by linarith : (-v) * (-v) + u * u = 1)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, map_neg, Complex.conj_ofReal, Matrix.one_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
    · exact_mod_cast (by linarith : u * u + (-v) * (-v) = 1)
    · ring
    · ring
    · exact_mod_cast (by linarith : v * v + u * u = 1)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, map_neg, Complex.conj_ofReal, Matrix.diagonal_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
    · exact_mod_cast (by linarith : (u * a + v * c) * u + (u * c + v * b) * v = (a + b + s) / 2)
    · exact_mod_cast (by linarith : (u * a + v * c) * (-v) + (u * c + v * b) * u = 0)
    · exact_mod_cast (by linarith : (-v * a + u * c) * u + (-v * c + u * b) * v = 0)
    · exact_mod_cast (by linarith : (-v * a + u * c) * (-v) + (-v * c + u * b) * u = (a + b - s) / 2)

lemma c50_hermitian_entropy_of_reindex_unitary_diag
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (e : α ≃ β)
    (B U : Matrix β β ℂ) (d : β → ℝ)
    (hAB : A = Matrix.reindex e.symm e.symm B)
    (hU1 : U.conjTranspose * U = 1) (hU2 : U * U.conjTranspose = 1)
    (hD : U.conjTranspose * B * U = Matrix.diagonal (fun i => (d i : ℂ))) :
    (-∑ i : α, hA.eigenvalues i * Real.log (hA.eigenvalues i) / Real.log 2) =
      (-∑ i : β, d i * Real.log (d i) / Real.log 2) := by
  let Uα : Matrix α α ℂ := Matrix.reindex e.symm e.symm U
  have hct : Uα.conjTranspose = Matrix.reindex e.symm e.symm U.conjTranspose := by
    ext i j
    simp only [Uα, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hmul : ∀ X Y : Matrix β β ℂ,
      Matrix.reindex e.symm e.symm X * Matrix.reindex e.symm e.symm Y =
        Matrix.reindex e.symm e.symm (X * Y) := fun X Y => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact Equiv.sum_comp e (fun k => X (e i) k * Y k (e j))
  have hUα1 : Uα.conjTranspose * Uα = 1 := by
    rw [hct]; change Matrix.reindex e.symm e.symm U.conjTranspose * Matrix.reindex e.symm e.symm U = 1
    rw [hmul, hU1]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.symm_symm, EmbeddingLike.apply_eq_iff_eq]
  have hUα2 : Uα * Uα.conjTranspose = 1 := by
    rw [hct]; change Matrix.reindex e.symm e.symm U * Matrix.reindex e.symm e.symm U.conjTranspose = 1
    rw [hmul, hU2]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.symm_symm, EmbeddingLike.apply_eq_iff_eq]
  have hDα : Uα.conjTranspose * A * Uα = Matrix.diagonal (fun i : α => (d (e i) : ℂ)) := by
    rw [hct, hAB]
    change Matrix.reindex e.symm e.symm U.conjTranspose *
      Matrix.reindex e.symm e.symm B * Matrix.reindex e.symm e.symm U = _
    rw [hmul, hmul, hD]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
      Equiv.symm_symm, EmbeddingLike.apply_eq_iff_eq]
  rw [← c9_hermitian_entropy_conj_unitary A Uα hA hUα1 hUα2]
  rw [c3_cutEntropy_diagonal_matrix (c9_hermitian_conj_unitary_isHermitian A Uα hA) (fun i => d (e i)) hDα]
  congr 1
  exact Equiv.sum_comp e (fun j => d j * Real.log (d j) / Real.log 2)

lemma c50_fromBlocks_diag {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {M₁ U₁ : Matrix ι₁ ι₁ ℂ} {M₂ U₂ : Matrix ι₂ ι₂ ℂ}
    {d₁ : ι₁ → ℂ} {d₂ : ι₂ → ℂ}
    (hU₁l : U₁.conjTranspose * U₁ = 1) (hU₁r : U₁ * U₁.conjTranspose = 1)
    (hD₁ : U₁.conjTranspose * M₁ * U₁ = Matrix.diagonal d₁)
    (hU₂l : U₂.conjTranspose * U₂ = 1) (hU₂r : U₂ * U₂.conjTranspose = 1)
    (hD₂ : U₂.conjTranspose * M₂ * U₂ = Matrix.diagonal d₂) :
    ∃ U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ,
      U.conjTranspose * U = 1 ∧
      U * U.conjTranspose = 1 ∧
      U.conjTranspose * Matrix.fromBlocks M₁ 0 0 M₂ * U =
        Matrix.diagonal (Sum.elim d₁ d₂) := by
  refine ⟨Matrix.fromBlocks U₁ 0 0 U₂, ?_, ?_, ?_⟩
  · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hU₁l, hU₂l]
    ext (i | i) (j | j) <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
        Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hU₁r, hU₂r]
    ext (i | i) (j | j) <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
        Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hD₁, hD₂]
    ext (i | i) (j | j) <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply,
        Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

lemma c50_copy2_block_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D U₀ : Matrix ι ι ℂ) (d : ι → ℂ)
    (hU1 : U₀.conjTranspose * U₀ = 1) (hU2 : U₀ * U₀.conjTranspose = 1)
    (hD : U₀.conjTranspose * ((2 : ℂ) • D) * U₀ = Matrix.diagonal d) :
    ∃ U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      U.conjTranspose * U = 1 ∧
      U * U.conjTranspose = 1 ∧
      U.conjTranspose * Matrix.fromBlocks D D D D * U =
        Matrix.diagonal (Sum.elim d (fun _ => 0)) := by
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc_def
  have hc_conj : star c = c := by rw [hc_def, Complex.star_def, Complex.conj_ofReal]
  have hc2 : c * c = (1 / 2 : ℂ) := by
    rw [hc_def]; norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  let H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := c • Matrix.fromBlocks (1 : Matrix ι ι ℂ) 1 1 (-1)
  let V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks U₀ 0 0 1
  have hHct : H.conjTranspose = H := by
    simp only [H, Matrix.conjTranspose_smul, hc_conj, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_neg]
  have hHH : H * H = 1 := by
    simp only [H, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, Matrix.fromBlocks_multiply,
      Matrix.mul_one, Matrix.mul_neg, neg_neg, add_neg_cancel]
    ext (i | i) (j | j) <;>
      simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
        mul_zero] <;>
      (try split_ifs) <;> ring
  have hHDH : H * Matrix.fromBlocks D D D D * H = Matrix.fromBlocks ((2 : ℂ) • D) 0 0 0 := by
    simp only [H, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, Matrix.fromBlocks_multiply,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_neg_cancel]
    ext (i | i) (j | j) <;>
      simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.zero_apply,
        smul_eq_mul] <;> ring
  have hV1 : V.conjTranspose * V = 1 := by
    simp only [V, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_one, hU1]
    ext (i | i) (j | j) <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
        Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  have hV2 : V * V.conjTranspose = 1 := by
    simp only [V, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_one, hU2]
    ext (i | i) (j | j) <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
        Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  refine ⟨H * V, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, hHct, Matrix.mul_assoc, ← Matrix.mul_assoc H H V,
      hHH, Matrix.one_mul, hV1]
  · rw [Matrix.conjTranspose_mul, hHct, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV2,
      Matrix.one_mul, hHH]
  · rw [Matrix.conjTranspose_mul, hHct]
    have hassoc : V.conjTranspose * H * Matrix.fromBlocks D D D D * (H * V) =
        V.conjTranspose * (H * Matrix.fromBlocks D D D D * H) * V := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hHDH]
    simp only [V, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, hD]
    ext (i | i) (j | j) <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply,
        Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, ite_self]

noncomputable def c50_Tcat : Tensor 4 (fun _ => 2 * 2) :=
  localFilterAct c48_catFilter (tensorProd W4 Bmix)

def c50_diagZ : Fin 4 → ℤ
  | 0 => 2
  | 1 => 3
  | 2 => 3
  | 3 => 1

def c50_val (a b c d : Fin 4) : ℤ :=
  if a.val / 2 + b.val / 2 + c.val / 2 + d.val / 2 = 1 then
    c50_diagZ a * c50_diagZ b * c50_diagZ c * c50_diagZ d *
      ((if a.val % 2 = b.val % 2 ∧ c.val % 2 = d.val % 2 then 1 else 0) +
       (if b.val % 2 = c.val % 2 ∧ d.val % 2 = a.val % 2 then 1 else 0))
  else 0

lemma c50_val_shift (a b c d : Fin 4) : c50_val b c d a = c50_val a b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

lemma c50_val_shift_k (k : Fin 4) (f : Fin 4 → Fin 4) :
    c50_val (f 0) (f 1) (f 2) (f 3) =
      c50_val (f k) (f (k + 1)) (f (k + 2)) (f (k + 3)) := by
  fin_cases k
  · rfl
  · exact (c50_val_shift _ _ _ _).symm
  · change c50_val (f 0) (f 1) (f 2) (f 3) = c50_val (f 2) (f 3) (f 0) (f 1)
    rw [← c50_val_shift, ← c50_val_shift]
  · change c50_val (f 0) (f 1) (f 2) (f 3) = c50_val (f 3) (f 0) (f 1) (f 2)
    rw [← c50_val_shift, ← c50_val_shift, ← c50_val_shift]

lemma c50_g0_int (a₁ a₂ : Fin 4) :
    (∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, c50_val a₁ b c d * c50_val a₂ b c d) =
      if a₁ = a₂ then ![13320, 20700, 8136, 3204] a₁ else 0 := by
  fin_cases a₁ <;> fin_cases a₂ <;> decide

lemma c50_normSq_int :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, c50_val a b c d * c50_val a b c d) = 45360 := by
  have h := fun a : Fin 4 => c50_g0_int a a
  simp only [↓reduceIte] at h
  simp_rw [h]
  decide

lemma c50_catDiag_eq (i : Fin (2 * 2)) : c48_catDiag i = (c50_diagZ i : ℂ) := by
  fin_cases i <;> simp [c48_catDiag, c50_diagZ]

lemma c50_finProd_fst (i : Fin (2 * 2)) :
    ((finProdFinEquiv.symm i : Fin 2 × Fin 2).1 : ℕ) = i.val / 2 := by
  fin_cases i <;> rfl

lemma c50_finProd_snd (i : Fin (2 * 2)) :
    ((finProdFinEquiv.symm i : Fin 2 × Fin 2).2 : ℕ) = i.val % 2 := by
  fin_cases i <;> rfl

lemma c50_Tcat_eq_val (f : Fin 4 → Fin (2 * 2)) :
    c50_Tcat f = (c50_val (f 0) (f 1) (f 2) (f 3) : ℂ) := by
  have h1 : c50_Tcat f = (∏ s : Fin 4, c48_catDiag (f s)) * tensorProd W4 Bmix f := by
    change ∑ g : Fin 4 → Fin (2 * 2),
      (∏ s : Fin 4, Matrix.diagonal c48_catDiag (f s) (g s)) * tensorProd W4 Bmix g = _
    rw [Finset.sum_eq_single f]
    · simp only [Matrix.diagonal_apply_eq]
    · intro g _ hgf
      have hex : ∃ s : Fin 4, f s ≠ g s := by
        by_contra hall
        push Not at hall
        exact hgf (funext fun s => (hall s).symm)
      rcases hex with ⟨s, hs⟩
      have hprod : (∏ t : Fin 4, Matrix.diagonal c48_catDiag (f t) (g t)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [Matrix.diagonal_apply, hs, ↓reduceIte])
      rw [hprod, zero_mul]
    · intro h; exact absurd (Finset.mem_univ f) h
  rw [h1, Fin.prod_univ_four]
  simp only [c50_catDiag_eq]
  change ((c50_diagZ (f 0) : ℂ) * (c50_diagZ (f 1) : ℂ) * (c50_diagZ (f 2) : ℂ) * (c50_diagZ (f 3) : ℂ)) *
    (W4 (fun s => (finProdFinEquiv.symm (f s)).1) * Bmix (fun s => (finProdFinEquiv.symm (f s)).2)) = _
  unfold W4 Bmix c50_val
  simp only [c50_finProd_fst, c50_finProd_snd, Fin.ext_iff]
  split_ifs <;> push_cast <;> ring

abbrev c50_PairIdx :=
  ((Fin 4 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2))

def c50_pairToFin : c50_PairIdx → Fin 4 × Fin 4
  | .inl (.inl (.inl 0)) => (2, 2)
  | .inl (.inl (.inl 1)) => (2, 3)
  | .inl (.inl (.inl 2)) => (3, 2)
  | .inl (.inl (.inl 3)) => (3, 3)
  | .inl (.inl (.inr 0)) => (0, 1)
  | .inl (.inl (.inr 1)) => (1, 0)
  | .inl (.inr (.inl 0)) => (0, 3)
  | .inl (.inr (.inl 1)) => (2, 1)
  | .inl (.inr (.inr 0)) => (1, 2)
  | .inl (.inr (.inr 1)) => (3, 0)
  | .inr (.inl 0) => (0, 0)
  | .inr (.inl 1) => (1, 1)
  | .inr (.inr (.inl 0)) => (0, 2)
  | .inr (.inr (.inl 1)) => (1, 3)
  | .inr (.inr (.inr 0)) => (2, 0)
  | .inr (.inr (.inr 1)) => (3, 1)

def c50_finToPair : Fin 4 × Fin 4 → c50_PairIdx
  | (2, 2) => .inl (.inl (.inl 0))
  | (2, 3) => .inl (.inl (.inl 1))
  | (3, 2) => .inl (.inl (.inl 2))
  | (3, 3) => .inl (.inl (.inl 3))
  | (0, 1) => .inl (.inl (.inr 0))
  | (1, 0) => .inl (.inl (.inr 1))
  | (0, 3) => .inl (.inr (.inl 0))
  | (2, 1) => .inl (.inr (.inl 1))
  | (1, 2) => .inl (.inr (.inr 0))
  | (3, 0) => .inl (.inr (.inr 1))
  | (0, 0) => .inr (.inl 0)
  | (1, 1) => .inr (.inl 1)
  | (0, 2) => .inr (.inr (.inl 0))
  | (1, 3) => .inr (.inr (.inl 1))
  | (2, 0) => .inr (.inr (.inr 0))
  | (3, 1) => .inr (.inr (.inr 1))

def c50_pairEquiv : (Fin 4 × Fin 4) ≃ c50_PairIdx where
  toFun := c50_finToPair
  invFun := c50_pairToFin
  left_inv := by decide
  right_inv := by
    intro x
    rcases x with ((x | x) | (x | x)) | (x | (x | x)) <;> fin_cases x <;> rfl

def c50_gPair_int (p₁ p₂ : Fin 4 × Fin 4) : ℤ :=
  ∑ c : Fin 4, ∑ d : Fin 4, c50_val p₁.1 p₁.2 c d * c50_val p₂.1 p₂.2 c d

def c50_M_Z : Matrix c50_PairIdx c50_PairIdx ℤ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks
      (Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℤ) 0 0 (Matrix.diagonal ![3060, 3060]))
      0 0
      (Matrix.fromBlocks !![144, 648; 648, 2916] 0 0 !![2916, 648; 648, 144]))
    0 0
    (Matrix.fromBlocks !![4896, 6480; 6480, 11664] 0 0
      (Matrix.fromBlocks !![5220, 3492; 3492, 3060] !![5220, 3492; 3492, 3060]
                         !![5220, 3492; 3492, 3060] !![5220, 3492; 3492, 3060]))

noncomputable def c50_pairSpec : c50_PairIdx → ℝ :=
  Sum.elim
    (Sum.elim
      (Sum.elim (fun _ => (0 : ℝ)) ![17 / 252, 17 / 252])
      (Sum.elim ![17 / 252, 0] ![17 / 252, 0]))
    (Sum.elim
      ![(115 + Real.sqrt 10309) / 630, (115 - Real.sqrt 10309) / 630]
      (Sum.elim ![(115 + Real.sqrt 10309) / 630, (115 - Real.sqrt 10309) / 630] (fun _ => 0)))

lemma c50_M_C_diag :
    ∃ U : Matrix c50_PairIdx c50_PairIdx ℂ,
      U.conjTranspose * U = 1 ∧
      U * U.conjTranspose = 1 ∧
      U.conjTranspose * (((45360 : ℂ)⁻¹) • c50_M_Z.map (Int.cast : ℤ → ℂ)) * U =
        Matrix.diagonal (fun i => (c50_pairSpec i : ℂ)) := by
  have hsqrtC : Real.sqrt ((144 - 2916 : ℝ) ^ 2 + 4 * 648 ^ 2) = 3060 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hsqrtC2 : Real.sqrt ((2916 - 144 : ℝ) ^ 2 + 4 * 648 ^ 2) = 3060 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hsqrtA : Real.sqrt ((4896 - 11664 : ℝ) ^ 2 + 4 * 6480 ^ 2) = 144 * Real.sqrt 10309 := by
    have : (4896 - 11664 : ℝ) ^ 2 + 4 * 6480 ^ 2 = 144 ^ 2 * 10309 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqrtD : Real.sqrt ((10440 - 6120 : ℝ) ^ 2 + 4 * 6984 ^ 2) = 144 * Real.sqrt 10309 := by
    have : (10440 - 6120 : ℝ) ^ 2 + 4 * 6984 ^ 2 = 144 ^ 2 * 10309 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rcases c50_sym2x2_orthog_diag 144 2916 648 (by norm_num) with ⟨UC1, hUC1l, hUC1r, hDC1⟩
  rcases c50_sym2x2_orthog_diag 2916 144 648 (by norm_num) with ⟨UC2, hUC2l, hUC2r, hDC2⟩
  rcases c50_sym2x2_orthog_diag 4896 11664 6480 (by norm_num) with ⟨UA2, hUA2l, hUA2r, hDA2⟩
  rcases c50_sym2x2_orthog_diag 10440 6120 6984 (by norm_num) with ⟨UD0, hUD0l, hUD0r, hDD0⟩
  simp only [Complex.ofReal_ofNat] at hDC1 hDC2 hDA2 hDD0
  have h2D : (2 : ℂ) • !![(5220 : ℂ), 3492; 3492, 3060] = !![(10440 : ℂ), 6984; 6984, 6120] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [← h2D] at hDD0
  rcases c50_copy2_block_diag !![(5220 : ℂ), 3492; 3492, 3060] UD0 _ hUD0l hUD0r hDD0 with
    ⟨UD, hUDl, hUDr, hDD⟩
  have hZ : (1 : Matrix (Fin 4) (Fin 4) ℂ).conjTranspose * (0 : Matrix (Fin 4) (Fin 4) ℂ) * 1 =
      Matrix.diagonal (fun _ => (0 : ℂ)) := by
    simp [Matrix.diagonal_zero]
  have hB : (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      Matrix.diagonal ![(3060 : ℂ), 3060] * 1 = Matrix.diagonal ![(3060 : ℂ), 3060] := by
    simp
  rcases c50_fromBlocks_diag (by simp) (by simp) hZ (by simp) (by simp) hB with
    ⟨U11, hU11l, hU11r, hD11⟩
  rcases c50_fromBlocks_diag hUC1l hUC1r hDC1 hUC2l hUC2r hDC2 with ⟨U12, hU12l, hU12r, hD12⟩
  rcases c50_fromBlocks_diag hU11l hU11r hD11 hU12l hU12r hD12 with ⟨U1, hU1l, hU1r, hD1⟩
  rcases c50_fromBlocks_diag hUA2l hUA2r hDA2 hUDl hUDr hDD with ⟨U2, hU2l, hU2r, hD2⟩
  rcases c50_fromBlocks_diag hU1l hU1r hD1 hU2l hU2r hD2 with ⟨U, hUl, hUr, hD⟩
  have hM_eq : c50_M_Z.map (Int.cast : ℤ → ℂ) =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℂ) 0 0 (Matrix.diagonal ![(3060 : ℂ), 3060]))
          0 0
          (Matrix.fromBlocks !![(144 : ℂ), 648; 648, 2916] 0 0 !![(2916 : ℂ), 648; 648, 144]))
        0 0
        (Matrix.fromBlocks !![(4896 : ℂ), 6480; 6480, 11664] 0 0
          (Matrix.fromBlocks !![(5220 : ℂ), 3492; 3492, 3060] !![(5220 : ℂ), 3492; 3492, 3060]
                             !![(5220 : ℂ), 3492; 3492, 3060] !![(5220 : ℂ), 3492; 3492, 3060])) := by
    ext i j
    rcases i with ((i | i) | (i | i)) | (i | (i | i)) <;>
      rcases j with ((j | j) | (j | j)) | (j | (j | j)) <;>
      (try fin_cases i) <;> (try fin_cases j) <;>
      simp [c50_M_Z]
  refine ⟨U, hUl, hUr, ?_⟩
  rw [hM_eq, Matrix.mul_smul, Matrix.smul_mul, hD]
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rcases i with ((i | i) | (i | i)) | (i | (i | i)) <;>
      fin_cases i <;>
      simp only [c50_pairSpec, Sum.elim_inl, Sum.elim_inr, hsqrtC, hsqrtC2, hsqrtA, hsqrtD] <;>
      push_cast <;> ring
  · simp only [hij, ↓reduceIte, mul_zero]

lemma c50_pairSpec_entropy :
    (-∑ i : c50_PairIdx, c50_pairSpec i * Real.log (c50_pairSpec i) / Real.log 2) =
      -(4 * ((17 / 252 : ℝ) * Real.log (17 / 252) / Real.log 2) +
        2 * (((115 + Real.sqrt 10309) / 630 : ℝ) *
          Real.log ((115 + Real.sqrt 10309) / 630) / Real.log 2) +
        2 * (((115 - Real.sqrt 10309) / 630 : ℝ) *
          Real.log ((115 - Real.sqrt 10309) / 630) / Real.log 2)) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_two, c50_pairSpec,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    zero_mul, zero_div, add_zero, zero_add]
  ring

lemma c50_sing_entropy_lower :
    (4257859 : ℝ) / 2434320 ≤
      -((37 / 126 : ℝ) * Real.log (37 / 126) / Real.log 2 +
        (115 / 252 : ℝ) * Real.log (115 / 252) / Real.log 2 +
        (113 / 630 : ℝ) * Real.log (113 / 630) / Real.log 2 +
        (89 / 1260 : ℝ) * Real.log (89 / 1260) / Real.log 2) := by
  have h0 := c50_neg_mul_log2_ge_of_pow (x := 37 / 126) (l := 37 / 126) (u := 37 / 126)
    (by norm_num) le_rfl le_rfl 53 30 (by norm_num) (by norm_num)
  have h1 := c50_neg_mul_log2_ge_of_pow (x := 115 / 252) (l := 115 / 252) (u := 115 / 252)
    (by norm_num) le_rfl le_rfl 26 23 (by norm_num) (by norm_num)
  have h2 := c50_neg_mul_log2_ge_of_pow (x := 113 / 630) (l := 113 / 630) (u := 113 / 630)
    (by norm_num) le_rfl le_rfl 57 23 (by norm_num) (by norm_num)
  have h3 := c50_neg_mul_log2_ge_of_pow (x := 89 / 1260) (l := 89 / 1260) (u := 89 / 1260)
    (by norm_num) le_rfl le_rfl 107 28 (by norm_num) (by norm_num)
  norm_num at h0 h1 h2 h3
  linarith

lemma c50_pair_entropy_lower :
    (475133591 : ℝ) / 202702500 ≤
      -(4 * ((17 / 252 : ℝ) * Real.log (17 / 252) / Real.log 2) +
        2 * (((115 + Real.sqrt 10309) / 630 : ℝ) *
          Real.log ((115 + Real.sqrt 10309) / 630) / Real.log 2) +
        2 * (((115 - Real.sqrt 10309) / 630 : ℝ) *
          Real.log ((115 - Real.sqrt 10309) / 630) / Real.log 2)) := by
  have hs_lo : (101533 : ℝ) / 1000 ≤ Real.sqrt 10309 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 10309 ≤ (101534 : ℝ) / 1000 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hB := c50_neg_mul_log2_ge_of_pow (x := 17 / 252) (l := 17 / 252) (u := 17 / 252)
    (by norm_num) le_rfl le_rfl 35 9 (by norm_num) (by norm_num)
  have hP := c50_neg_mul_log2_ge_of_pow
    (x := (115 + Real.sqrt 10309) / 630) (l := 216533 / 630000) (u := 36089 / 105000)
    (by norm_num) (by linarith) (by linarith) 20 13 (by norm_num) (by norm_num)
  have hM := c50_neg_mul_log2_ge_of_pow
    (x := (115 - Real.sqrt 10309) / 630) (l := 6733 / 315000) (u := 4489 / 210000)
    (by norm_num) (by linarith) (by linarith) 61 11 (by norm_num) (by norm_num)
  norm_num at hB hP hM
  linarith

lemma c50_crofton_combo_gt_399 {S_sing S_pair : ℝ}
    (hs : (4257859 : ℝ) / 2434320 ≤ S_sing)
    (hp : (475133591 : ℝ) / 202702500 ≤ S_pair) :
    (399 : ℝ) / 100 <
      (1 - Real.sqrt 2 / 2) * (S_sing + S_sing + S_sing + S_sing) +
        (Real.sqrt 2 - 1) * (S_pair + S_pair) := by
  have hrt2_lo : (14142 : ℝ) / 10000 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hrt2_hi : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by linarith
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by linarith
  have h1 : (1 - Real.sqrt 2 / 2) * (4 * ((4257859 : ℝ) / 2434320)) ≤
      (1 - Real.sqrt 2 / 2) * (S_sing + S_sing + S_sing + S_sing) :=
    mul_le_mul_of_nonneg_left (by linarith) hw1
  have h2 : (Real.sqrt 2 - 1) * (2 * ((475133591 : ℝ) / 202702500)) ≤
      (Real.sqrt 2 - 1) * (S_pair + S_pair) :=
    mul_le_mul_of_nonneg_left (by linarith) hw2
  nlinarith

def c50_singEquiv (k : Fin 4) :
    ((s : ({k} : Finset (Fin 4))) → Fin ((fun _ : Fin 4 => 2 * 2) s.1)) ≃ Fin 4 where
  toFun f := f ⟨k, Finset.mem_singleton_self k⟩
  invFun a _ := a
  left_inv f := by
    funext s
    have hs : s = ⟨k, Finset.mem_singleton_self k⟩ := Subtype.ext (Finset.mem_singleton.mp s.2)
    rw [hs]
  right_inv _ := rfl

def c50_adjPairEquiv (k : Fin 4) :
    ((s : ({k, k + 1} : Finset (Fin 4))) → Fin ((fun _ : Fin 4 => 2 * 2) s.1)) ≃ Fin 4 × Fin 4 where
  toFun f := (f ⟨k, Finset.mem_insert_self k _⟩,
              f ⟨k + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  invFun p s := if s.1 = k then p.1 else p.2
  left_inv f := by
    funext s
    have hne : k + 1 ≠ k := by fin_cases k <;> decide
    rcases Finset.mem_insert.mp s.2 with h1 | h2
    · have hs : s = ⟨k, Finset.mem_insert_self k _⟩ := Subtype.ext h1
      subst hs; simp only [↓reduceIte]
    · have h2' : s.1 = k + 1 := Finset.mem_singleton.mp h2
      have hs : s = ⟨k + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ := Subtype.ext h2'
      subst hs; simp only [hne, ↓reduceIte]
  right_inv p := by
    have hne : k + 1 ≠ k := by fin_cases k <;> decide
    exact Prod.ext (by simp only [↓reduceIte]) (by simp only [hne, ↓reduceIte])

lemma c50_sum_fin4_fun {M : Type*} [AddCommMonoid M] (k : Fin 4)
    (F : (Fin 4 → Fin (2 * 2)) → M) :
    ∑ f : Fin 4 → Fin (2 * 2), F f =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        F (fun s => if s = k then a else if s = k + 1 then b else if s = k + 2 then c else d) := by
  let e : (Fin 4 → Fin (2 * 2)) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
    { toFun := fun f => (f k, f (k + 1), f (k + 2), f (k + 3))
      invFun := fun p s => if s = k then p.1 else if s = k + 1 then p.2.1
        else if s = k + 2 then p.2.2.1 else p.2.2.2
      left_inv := fun f => by
        funext s
        fin_cases k <;> fin_cases s <;> rfl
      right_inv := fun ⟨a, b, c, d⟩ => by
        fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e.symm F]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_symm_mk]

lemma c50_Tcat_normSq_sum :
    ∑ f : Fin 4 → Fin (2 * 2), Complex.normSq (c50_Tcat f) = 45360 := by
  rw [c50_sum_fin4_fun 0]
  have h1 : ∀ a b c d : Fin 4,
      Complex.normSq (c50_Tcat (fun s => if s = 0 then a else if s = 1 then b else if s = 2 then c else d)) =
        (c50_val a b c d : ℝ) * (c50_val a b c d : ℝ) := by
    intro a b c d
    rw [c50_Tcat_eq_val]
    change Complex.normSq (c50_val a b c d : ℂ) = _
    have hcast : (c50_val a b c d : ℂ) = ((c50_val a b c d : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.normSq_ofReal]
  simp_rw [show (0 : Fin 4) + 1 = 1 from rfl, show (0 : Fin 4) + 2 = 2 from rfl, h1]
  have h2 := congrArg (Int.cast (R := ℝ)) c50_normSq_int
  push_cast at h2
  exact h2

lemma c50_rdm_isHermitian {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) (L : Finset (Fin n)) :
    (reducedDensityMatrix T L).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, reducedDensityMatrix, star_sum, star_mul', star_star, mul_comm]

def c50_singComplEquiv (k : Fin 4) :
    ((s : {s : Fin 4 // s ∉ ({k} : Finset (Fin 4))}) → Fin ((fun _ : Fin 4 => 2 * 2) s.1)) ≃
      Fin 4 × Fin 4 × Fin 4 where
  toFun g :=
    (g ⟨k + 1, by fin_cases k <;> decide⟩,
     g ⟨k + 2, by fin_cases k <;> decide⟩,
     g ⟨k + 3, by fin_cases k <;> decide⟩)
  invFun p s :=
    if s.1 = k + 1 then p.1 else if s.1 = k + 2 then p.2.1 else p.2.2
  left_inv g := by
    funext ⟨s, hs⟩
    have hne : s ≠ k := fun h => hs (h ▸ Finset.mem_singleton_self k)
    have h1 : s = k + 1 ∨ s = k + 2 ∨ s = k + 3 := by revert s k hne; decide
    rcases h1 with rfl | rfl | rfl
    · simp only [↓reduceIte]
    · have hne21 : k + 2 ≠ k + 1 := by fin_cases k <;> decide
      simp only [hne21, ↓reduceIte]
    · have hne31 : k + 3 ≠ k + 1 := by fin_cases k <;> decide
      have hne32 : k + 3 ≠ k + 2 := by fin_cases k <;> decide
      simp only [hne31, hne32, ↓reduceIte]
  right_inv := fun ⟨b, c, d⟩ => by
    have hne21 : k + 2 ≠ k + 1 := by fin_cases k <;> decide
    have hne31 : k + 3 ≠ k + 1 := by fin_cases k <;> decide
    have hne32 : k + 3 ≠ k + 2 := by fin_cases k <;> decide
    simp only [hne21, hne31, hne32, ↓reduceIte]

lemma c50_cutEntropy_zero {n : ℕ} {dim : Fin n → ℕ} (L : Finset (Fin n)) :
    cutEntropy (0 : Tensor n dim) L = 0 := by
  unfold cutEntropy
  have hdiag : reducedDensityMatrix (0 : Tensor n dim) L =
      Matrix.diagonal (fun _ => ((0 : ℝ) : ℂ)) := by
    ext a b
    simp [reducedDensityMatrix, normalizeTensor]
  rw [c3_cutEntropy_diagonal_matrix (c50_rdm_isHermitian 0 L) (fun _ => (0 : ℝ)) hdiag]
  simp

lemma c51_Tcat_normSq : tensorNormSq c50_Tcat = 45360 := by
  have h := c50_Tcat_normSq_sum
  unfold tensorNormSq
  simpa [Complex.normSq_eq_norm_sq] using h

noncomputable def c51_singSpec : Fin 4 → ℝ :=
  ![37 / 126, 115 / 252, 113 / 630, 89 / 1260]

lemma c51_Tcat_rdm_singleton (k : Fin 4) :
    reducedDensityMatrix c50_Tcat {k} =
      Matrix.reindex (c50_singEquiv k).symm (c50_singEquiv k).symm
        (Matrix.diagonal (fun i : Fin 4 => (c51_singSpec i : ℂ))) := by
  ext a b
  rw [c37_reducedDensityMatrix_eq_smul, c51_Tcat_normSq, Matrix.smul_apply, smul_eq_mul]
  have hsum : c14_unnormRDM c50_Tcat {k} a b =
      ((if c50_singEquiv k a = c50_singEquiv k b
        then ![13320, 20700, 8136, 3204] (c50_singEquiv k a) else 0 : ℤ) : ℂ) := by
    change ∑ c : (s : {s : Fin 4 // s ∉ ({k} : Finset (Fin 4))}) → Fin ((fun _ : Fin 4 => 2 * 2) s.1),
        c50_Tcat (fun s => if h : s ∈ ({k} : Finset (Fin 4)) then a ⟨s, h⟩ else c ⟨s, h⟩) *
        star (c50_Tcat (fun s => if h : s ∈ ({k} : Finset (Fin 4)) then b ⟨s, h⟩ else c ⟨s, h⟩)) = _
    have hterm : ∀ c : (s : {s : Fin 4 // s ∉ ({k} : Finset (Fin 4))}) → Fin ((fun _ : Fin 4 => 2 * 2) s.1),
        c50_Tcat (fun s => if h : s ∈ ({k} : Finset (Fin 4)) then a ⟨s, h⟩ else c ⟨s, h⟩) *
        star (c50_Tcat (fun s => if h : s ∈ ({k} : Finset (Fin 4)) then b ⟨s, h⟩ else c ⟨s, h⟩)) =
          ((c50_val (c50_singEquiv k a) (c50_singComplEquiv k c).1
              (c50_singComplEquiv k c).2.1 (c50_singComplEquiv k c).2.2 *
            c50_val (c50_singEquiv k b) (c50_singComplEquiv k c).1
              (c50_singComplEquiv k c).2.1 (c50_singComplEquiv k c).2.2 : ℤ) : ℂ) := by
      intro c
      let fa : Fin 4 → Fin 4 := fun s => if h : s ∈ ({k} : Finset (Fin 4)) then a ⟨s, h⟩ else c ⟨s, h⟩
      let fb : Fin 4 → Fin 4 := fun s => if h : s ∈ ({k} : Finset (Fin 4)) then b ⟨s, h⟩ else c ⟨s, h⟩
      change c50_Tcat fa * star (c50_Tcat fb) = _
      rw [c50_Tcat_eq_val fa, c50_Tcat_eq_val fb, c50_val_shift_k k fa, c50_val_shift_k k fb]
      have hfa : fa k = c50_singEquiv k a ∧ fa (k + 1) = (c50_singComplEquiv k c).1 ∧
          fa (k + 2) = (c50_singComplEquiv k c).2.1 ∧ fa (k + 3) = (c50_singComplEquiv k c).2.2 := by
        dsimp only [fa]; fin_cases k <;> simp [c50_singEquiv, c50_singComplEquiv]
      have hfb : fb k = c50_singEquiv k b ∧ fb (k + 1) = (c50_singComplEquiv k c).1 ∧
          fb (k + 2) = (c50_singComplEquiv k c).2.1 ∧ fb (k + 3) = (c50_singComplEquiv k c).2.2 := by
        dsimp only [fb]; fin_cases k <;> simp [c50_singEquiv, c50_singComplEquiv]
      rw [hfa.1, hfa.2.1, hfa.2.2.1, hfa.2.2.2,
          hfb.1, hfb.2.1, hfb.2.2.1, hfb.2.2.2, Complex.star_def, map_intCast, ← Int.cast_mul]
    simp_rw [hterm]
    rw [Fintype.sum_equiv (c50_singComplEquiv k) _
      (fun p : Fin 4 × Fin 4 × Fin 4 =>
        ((c50_val (c50_singEquiv k a) p.1 p.2.1 p.2.2 *
          c50_val (c50_singEquiv k b) p.1 p.2.1 p.2.2 : ℤ) : ℂ)) (fun _ => rfl)]
    rw [← Int.cast_sum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [c50_g0_int]
  rw [hsum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]; generalize c50_singEquiv k b = i; fin_cases i <;> simp [c51_singSpec] <;> norm_num
  · simp

lemma c51_Tcat_cutEntropy_singleton (k : Fin 4) :
    (4257859 : ℝ) / 2434320 ≤ cutEntropy c50_Tcat {k} := by
  have h := c50_hermitian_entropy_of_reindex_unitary_diag
    (reducedDensityMatrix c50_Tcat {k}) (c50_rdm_isHermitian c50_Tcat {k})
    (c50_singEquiv k) (Matrix.diagonal (fun i : Fin 4 => (c51_singSpec i : ℂ))) 1 c51_singSpec
    (c51_Tcat_rdm_singleton k) (by simp) (by simp) (by simp)
  change (-∑ i, (c50_rdm_isHermitian c50_Tcat {k}).eigenvalues i *
    Real.log ((c50_rdm_isHermitian c50_Tcat {k}).eigenvalues i) / Real.log 2) ≥ _
  rw [h, Fin.sum_univ_four]
  simpa [c51_singSpec] using c50_sing_entropy_lower

def c51_adjPairComplEquiv (k : Fin 4) :
    ((s : {s : Fin 4 // s ∉ ({k, k + 1} : Finset (Fin 4))}) → Fin ((fun _ : Fin 4 => 2 * 2) s.1)) ≃
      Fin 4 × Fin 4 where
  toFun g := (g ⟨k + 2, by fin_cases k <;> decide⟩, g ⟨k + 3, by fin_cases k <;> decide⟩)
  invFun p s := if s.1 = k + 2 then p.1 else p.2
  left_inv g := by
    funext ⟨s, hs⟩
    fin_cases k <;> fin_cases s <;> first | (exfalso; exact hs (by decide)) | simp_all
  right_inv p := by rcases p with ⟨p1, p2⟩; fin_cases k <;> rfl

lemma c52_pairEquiv_symm (i : c50_PairIdx) :
    c50_pairEquiv.symm i = c50_pairToFin i := rfl

lemma c52_Tcat_def_eq :
    c50_Tcat = localFilterAct c48_catFilter (tensorProd W4 Bmix) := rfl

lemma c52_w4_bmix_ent_gt
    (hpair : ∀ k : Fin 4, (475133591 : ℝ) / 202702500 ≤ cutEntropy c50_Tcat {k, k + 1}) :
    (399 : ℝ) / 100 < squareCroftonEntropy c50_Tcat := by
  have hs0 := c51_Tcat_cutEntropy_singleton 0
  have hs1 := c51_Tcat_cutEntropy_singleton 1
  have hs2 := c51_Tcat_cutEntropy_singleton 2
  have hs3 := c51_Tcat_cutEntropy_singleton 3
  have hp0 : (475133591 : ℝ) / 202702500 ≤ cutEntropy c50_Tcat {0, 1} := hpair 0
  have hp1 : (475133591 : ℝ) / 202702500 ≤ cutEntropy c50_Tcat {1, 2} := hpair 1
  have h1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    linarith
  have h2 : 0 ≤ Real.sqrt 2 - 1 := by
    have hsq : 1 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hcomb := c50_crofton_combo_gt_399 (le_refl _) (le_refl _)
  rw [c42_check_sq_def]
  have ha : (1 - Real.sqrt 2 / 2) *
      ((4257859 : ℝ) / 2434320 + (4257859 : ℝ) / 2434320 +
        (4257859 : ℝ) / 2434320 + (4257859 : ℝ) / 2434320) ≤
      (1 - Real.sqrt 2 / 2) *
        (cutEntropy c50_Tcat {0} + cutEntropy c50_Tcat {1} +
          cutEntropy c50_Tcat {2} + cutEntropy c50_Tcat {3}) :=
    mul_le_mul_of_nonneg_left (by linarith) h1
  have hb : (Real.sqrt 2 - 1) *
      ((475133591 : ℝ) / 202702500 + (475133591 : ℝ) / 202702500) ≤
      (Real.sqrt 2 - 1) * (cutEntropy c50_Tcat {0, 1} + cutEntropy c50_Tcat {1, 2}) :=
    mul_le_mul_of_nonneg_left (by linarith) h2
  linarith

lemma c52_w4_plus_bmix_lt_399 :
    squareCroftonSup W4 + squareCroftonSup Bmix < (399 : ℝ) / 100 := by
  have hw4 := qte_qit_benchmark_table.2.2.2.1.1
  have hbmix := qte_qit_benchmark_table.2.2.2.2.1
  have hnum := c48_w4_plus_bmix_numeric_upper
  have hw1 : w1 = 1 - Real.sqrt 2 / 2 := rfl
  have hw2 : w2 = Real.sqrt 2 - 1 := rfl
  rw [hw4, hw1, hw2]
  linarith

def c53_gPair_fast (p₁ p₂ : Fin 4 × Fin 4) : ℤ :=
  (c50_val p₁.1 p₁.2 0 0 * c50_val p₂.1 p₂.2 0 0 + c50_val p₁.1 p₁.2 0 1 * c50_val p₂.1 p₂.2 0 1 +
   c50_val p₁.1 p₁.2 0 2 * c50_val p₂.1 p₂.2 0 2 + c50_val p₁.1 p₁.2 0 3 * c50_val p₂.1 p₂.2 0 3) +
  (c50_val p₁.1 p₁.2 1 0 * c50_val p₂.1 p₂.2 1 0 + c50_val p₁.1 p₁.2 1 1 * c50_val p₂.1 p₂.2 1 1 +
   c50_val p₁.1 p₁.2 1 2 * c50_val p₂.1 p₂.2 1 2 + c50_val p₁.1 p₁.2 1 3 * c50_val p₂.1 p₂.2 1 3) +
  (c50_val p₁.1 p₁.2 2 0 * c50_val p₂.1 p₂.2 2 0 + c50_val p₁.1 p₁.2 2 1 * c50_val p₂.1 p₂.2 2 1 +
   c50_val p₁.1 p₁.2 2 2 * c50_val p₂.1 p₂.2 2 2 + c50_val p₁.1 p₁.2 2 3 * c50_val p₂.1 p₂.2 2 3) +
  (c50_val p₁.1 p₁.2 3 0 * c50_val p₂.1 p₂.2 3 0 + c50_val p₁.1 p₁.2 3 1 * c50_val p₂.1 p₂.2 3 1 +
   c50_val p₁.1 p₁.2 3 2 * c50_val p₂.1 p₂.2 3 2 + c50_val p₁.1 p₁.2 3 3 * c50_val p₂.1 p₂.2 3 3)

lemma c53_gPair_int_eq_fast (p₁ p₂ : Fin 4 × Fin 4) :
    c50_gPair_int p₁ p₂ = c53_gPair_fast p₁ p₂ := by
  simp only [c50_gPair_int, c53_gPair_fast, Fin.sum_univ_four]

lemma c53_M_Z_row_0 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inl (.inl (.inl 0)))) (c50_pairToFin j) = c50_M_Z (.inl (.inl (.inl 0))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_1 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inl (.inl (.inl 1)))) (c50_pairToFin j) = c50_M_Z (.inl (.inl (.inl 1))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_2 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inl (.inl (.inl 2)))) (c50_pairToFin j) = c50_M_Z (.inl (.inl (.inl 2))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_3 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inl (.inl (.inl 3)))) (c50_pairToFin j) = c50_M_Z (.inl (.inl (.inl 3))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_4 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inl (.inl (.inr 0)))) (c50_pairToFin j) = c50_M_Z (.inl (.inl (.inr 0))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_5 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inl (.inl (.inr 1)))) (c50_pairToFin j) = c50_M_Z (.inl (.inl (.inr 1))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_6 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inl (.inr (.inl 0)))) (c50_pairToFin j) = c50_M_Z (.inl (.inr (.inl 0))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_7 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inl (.inr (.inl 1)))) (c50_pairToFin j) = c50_M_Z (.inl (.inr (.inl 1))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_8 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inl (.inr (.inr 0)))) (c50_pairToFin j) = c50_M_Z (.inl (.inr (.inr 0))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_9 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inl (.inr (.inr 1)))) (c50_pairToFin j) = c50_M_Z (.inl (.inr (.inr 1))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_10 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inr (.inl 0))) (c50_pairToFin j) = c50_M_Z (.inr (.inl 0)) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_11 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inr (.inl 1))) (c50_pairToFin j) = c50_M_Z (.inr (.inl 1)) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_12 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inr (.inr (.inl 0)))) (c50_pairToFin j) = c50_M_Z (.inr (.inr (.inl 0))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_13 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inr (.inr (.inl 1)))) (c50_pairToFin j) = c50_M_Z (.inr (.inr (.inl 1))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_14 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inr (.inr (.inr 0)))) (c50_pairToFin j) = c50_M_Z (.inr (.inr (.inr 0))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_M_Z_row_15 (j : c50_PairIdx) : c53_gPair_fast (c50_pairToFin (.inr (.inr (.inr 1)))) (c50_pairToFin j) = c50_M_Z (.inr (.inr (.inr 1))) j := by rcases j with (((j | j) | (j | j)) | (j | (j | j))) <;> fin_cases j <;> rfl

lemma c53_gPair_eq_M_Z (i j : c50_PairIdx) :
    c50_gPair_int (c50_pairToFin i) (c50_pairToFin j) = c50_M_Z i j := by
  rw [c53_gPair_int_eq_fast]
  rcases i with (((i | i) | (i | i)) | (i | (i | i))) <;> fin_cases i
  · exact c53_M_Z_row_0 j
  · exact c53_M_Z_row_1 j
  · exact c53_M_Z_row_2 j
  · exact c53_M_Z_row_3 j
  · exact c53_M_Z_row_4 j
  · exact c53_M_Z_row_5 j
  · exact c53_M_Z_row_6 j
  · exact c53_M_Z_row_7 j
  · exact c53_M_Z_row_8 j
  · exact c53_M_Z_row_9 j
  · exact c53_M_Z_row_10 j
  · exact c53_M_Z_row_11 j
  · exact c53_M_Z_row_12 j
  · exact c53_M_Z_row_13 j
  · exact c53_M_Z_row_14 j
  · exact c53_M_Z_row_15 j

lemma c53_Tcat_rdm_adjPair (k : Fin 4) :
    reducedDensityMatrix c50_Tcat {k, k + 1} =
      Matrix.reindex ((c50_adjPairEquiv k).trans c50_pairEquiv).symm
        ((c50_adjPairEquiv k).trans c50_pairEquiv).symm
        (((45360 : ℂ)⁻¹) • c50_M_Z.map (Int.cast : ℤ → ℂ)) := by
  ext a b
  rw [c37_reducedDensityMatrix_eq_smul, c51_Tcat_normSq, Matrix.smul_apply, smul_eq_mul]
  have hsum : c14_unnormRDM c50_Tcat {k, k + 1} a b =
      ((c50_M_Z (c50_pairEquiv (c50_adjPairEquiv k a))
          (c50_pairEquiv (c50_adjPairEquiv k b)) : ℤ) : ℂ) := by
    change ∑ c : (s : {s : Fin 4 // s ∉ ({k, k + 1} : Finset (Fin 4))}) →
        Fin ((fun _ : Fin 4 => 2 * 2) s.1),
      c50_Tcat (fun s => if h : s ∈ ({k, k + 1} : Finset (Fin 4)) then a ⟨s, h⟩ else c ⟨s, h⟩) *
      star (c50_Tcat (fun s => if h : s ∈ ({k, k + 1} : Finset (Fin 4)) then b ⟨s, h⟩ else c ⟨s, h⟩)) = _
    have hk0 : k ∈ ({k, k + 1} : Finset (Fin 4)) := Finset.mem_insert_self k _
    have hk1 : k + 1 ∈ ({k, k + 1} : Finset (Fin 4)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hk2 : k + 2 ∉ ({k, k + 1} : Finset (Fin 4)) := by fin_cases k <;> decide
    have hk3 : k + 3 ∉ ({k, k + 1} : Finset (Fin 4)) := by fin_cases k <;> decide
    have hval : ∀ (x : (s : ({k, k + 1} : Finset (Fin 4))) → Fin ((fun _ : Fin 4 => 2 * 2) s.1))
        (c : (s : {s : Fin 4 // s ∉ ({k, k + 1} : Finset (Fin 4))}) → Fin ((fun _ : Fin 4 => 2 * 2) s.1)),
        c50_Tcat (fun s => if h : s ∈ ({k, k + 1} : Finset (Fin 4)) then x ⟨s, h⟩ else c ⟨s, h⟩) =
          (c50_val (c50_adjPairEquiv k x).1 (c50_adjPairEquiv k x).2
            (c51_adjPairComplEquiv k c).1 (c51_adjPairComplEquiv k c).2 : ℂ) := by
      intro x c
      let fx : Fin 4 → Fin 4 := fun s =>
        if h : s ∈ ({k, k + 1} : Finset (Fin 4)) then x ⟨s, h⟩ else c ⟨s, h⟩
      change c50_Tcat fx = _
      rw [c50_Tcat_eq_val fx, c50_val_shift_k k fx]
      simp only [fx, hk0, hk1, hk2, hk3, ↓reduceDIte, c50_adjPairEquiv, c51_adjPairComplEquiv,
        Equiv.coe_fn_mk]
    have hterm : ∀ c : (s : {s : Fin 4 // s ∉ ({k, k + 1} : Finset (Fin 4))}) →
        Fin ((fun _ : Fin 4 => 2 * 2) s.1),
        c50_Tcat (fun s => if h : s ∈ ({k, k + 1} : Finset (Fin 4)) then a ⟨s, h⟩ else c ⟨s, h⟩) *
        star (c50_Tcat (fun s => if h : s ∈ ({k, k + 1} : Finset (Fin 4)) then b ⟨s, h⟩ else c ⟨s, h⟩)) =
        ((c50_val (c50_adjPairEquiv k a).1 (c50_adjPairEquiv k a).2
            (c51_adjPairComplEquiv k c).1 (c51_adjPairComplEquiv k c).2 *
          c50_val (c50_adjPairEquiv k b).1 (c50_adjPairEquiv k b).2
            (c51_adjPairComplEquiv k c).1 (c51_adjPairComplEquiv k c).2 : ℤ) : ℂ) := by
      intro c
      rw [hval a c, hval b c, star_intCast, ← Int.cast_mul]
    simp_rw [hterm]
    rw [Fintype.sum_equiv (c51_adjPairComplEquiv k)
      (fun c => ((c50_val (c50_adjPairEquiv k a).1 (c50_adjPairEquiv k a).2
            (c51_adjPairComplEquiv k c).1 (c51_adjPairComplEquiv k c).2 *
          c50_val (c50_adjPairEquiv k b).1 (c50_adjPairEquiv k b).2
            (c51_adjPairComplEquiv k c).1 (c51_adjPairComplEquiv k c).2 : ℤ) : ℂ))
      (fun p => ((c50_val (c50_adjPairEquiv k a).1 (c50_adjPairEquiv k a).2 p.1 p.2 *
          c50_val (c50_adjPairEquiv k b).1 (c50_adjPairEquiv k b).2 p.1 p.2 : ℤ) : ℂ))
      (fun _ => rfl), Fintype.sum_prod_type]
    have hcast :
        (∑ c : Fin 4, ∑ d : Fin 4,
          ((c50_val (c50_adjPairEquiv k a).1 (c50_adjPairEquiv k a).2 c d *
            c50_val (c50_adjPairEquiv k b).1 (c50_adjPairEquiv k b).2 c d : ℤ) : ℂ)) =
        ((c50_gPair_int (c50_adjPairEquiv k a) (c50_adjPairEquiv k b) : ℤ) : ℂ) := by
      simp only [c50_gPair_int, Int.cast_sum]
    have hZ : c50_gPair_int (c50_adjPairEquiv k a) (c50_adjPairEquiv k b) =
        c50_M_Z (c50_pairEquiv (c50_adjPairEquiv k a))
          (c50_pairEquiv (c50_adjPairEquiv k b)) := by
      have h1 := c53_gPair_eq_M_Z
        (c50_pairEquiv (c50_adjPairEquiv k a)) (c50_pairEquiv (c50_adjPairEquiv k b))
      simpa only [← c52_pairEquiv_symm, Equiv.symm_apply_apply] using h1
    rw [hcast, hZ]
  rw [hsum]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.trans_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  congr 1
  push_cast
  rw [one_div]

lemma c53_Tcat_cutEntropy_adjPair (k : Fin 4) :
    (475133591 : ℝ) / 202702500 ≤ cutEntropy c50_Tcat {k, k + 1} := by
  rcases c50_M_C_diag with ⟨U, hU1, hU2, hD⟩
  have h := c50_hermitian_entropy_of_reindex_unitary_diag
    (reducedDensityMatrix c50_Tcat {k, k + 1}) (c50_rdm_isHermitian c50_Tcat {k, k + 1})
    ((c50_adjPairEquiv k).trans c50_pairEquiv)
    (((45360 : ℂ)⁻¹) • c50_M_Z.map (Int.cast : ℤ → ℂ)) U c50_pairSpec
    (c53_Tcat_rdm_adjPair k) hU1 hU2 hD
  change (475133591 : ℝ) / 202702500 ≤
    -∑ i, (c50_rdm_isHermitian c50_Tcat {k, k + 1}).eigenvalues i *
      Real.log ((c50_rdm_isHermitian c50_Tcat {k, k + 1}).eigenvalues i) / Real.log 2
  rw [h, c50_pairSpec_entropy]
  exact c50_pair_entropy_lower

lemma c53_squareCroftonEntropy_localFilterAct_le_price {dim : Fin 4 → ℕ}
    (T : Tensor 4 dim) (A : ∀ s : Fin 4, Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hA : localInvertible A) :
    squareCroftonEntropy (localFilterAct A T) ≤ squareCroftonSup T := by
  have hbdd : BddAbove {v | ∃ B, localInvertible B ∧ v = squareCroftonEntropy (localFilterAct B T)} := by
    refine ⟨squareCutRankBound T, ?_⟩
    rintro _ ⟨B, _, rfl⟩
    exact (c29_squareCroftonEntropy_le_cutRankBound (localFilterAct B T)).trans
      (c28_cutRankBound_localFilterAct_le B T)
  exact le_csSup hbdd ⟨A, hA, rfl⟩

theorem c53_w4_bmix_catalysis :
    squareCroftonSup W4 + squareCroftonSup Bmix <
      squareCroftonSup (tensorProd W4 Bmix) := by
  have h1 : (399 : ℝ) / 100 < squareCroftonEntropy c50_Tcat :=
    c52_w4_bmix_ent_gt c53_Tcat_cutEntropy_adjPair
  have h2 : squareCroftonEntropy c50_Tcat ≤
      squareCroftonSup (tensorProd W4 Bmix) := by
    rw [c52_Tcat_def_eq]
    exact c53_squareCroftonEntropy_localFilterAct_le_price
      (tensorProd W4 Bmix) c48_catFilter c48_catFilter_invertible
  linarith [c52_w4_plus_bmix_lt_399]

noncomputable def c55_regZeta {dim : Fin 4 → ℕ} (T : Tensor 4 dim) : ℝ :=
  (2 : ℝ) ^ (qte_regSquareCroftonPrice T / 2)

lemma regZeta_eq_internal {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    regZeta T = c55_regZeta T := by
  unfold regZeta c55_regZeta
  rw [regSquareCroftonSup_eq_internal]

lemma c55_regZeta_directSum_superadd {d₁ d₂ : Fin 4 → ℕ}
    (T₁ : Tensor 4 d₁) (T₂ : Tensor 4 d₂) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) :
    c55_regZeta T₁ + c55_regZeta T₂ ≤ c55_regZeta (directSum T₁ T₂) :=
  c41_qte_reg_directSum_lse T₁ T₂ hT₁ hT₂

lemma c55_shannon_le_log2_card {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin m, p j = 1) :
    (-∑ j : Fin m, p j * Real.log (p j) / Real.log 2) ≤
      Real.log (m : ℝ) / Real.log 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ j : Fin m,
      p j - 1 / (m : ℝ) ≤ p j * Real.log (p j) + p j * Real.log (m : ℝ) := by
    intro j
    by_cases h0 : p j = 0
    · rw [h0]
      simp only [zero_mul, zero_add, zero_sub]
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hm_pos)]
    · have hp_pos : 0 < p j := lt_of_le_of_ne (hp0 j) (Ne.symm h0)
      have hmx_pos : 0 < (m : ℝ) * p j := mul_pos hm_pos hp_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) hmx_pos)
      rw [Real.log_div (by norm_num) (ne_of_gt hmx_pos), Real.log_one, zero_sub,
          Real.log_mul (ne_of_gt hm_pos) (ne_of_gt hp_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
      have hsimp : p j * (1 / ((m : ℝ) * p j) - 1) = 1 / (m : ℝ) - p j := by
        have hne : p j ≠ 0 := ne_of_gt hp_pos
        calc p j * (1 / ((m : ℝ) * p j) - 1)
            = (1 * p j) / ((m : ℝ) * p j) - p j := by ring
          _ = 1 / (m : ℝ) - p j := by rw [mul_div_mul_right (1 : ℝ) (m : ℝ) hne]
      rw [hsimp] at hmul
      linarith
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hm_pos), sub_self] at hsum_le
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at hsum_le
  have hneg : -(∑ j : Fin m, p j * Real.log (p j)) ≤ Real.log (m : ℝ) := by linarith
  have hdiv : -(∑ j : Fin m, p j * Real.log (p j)) / Real.log 2 ≤ Real.log (m : ℝ) / Real.log 2 :=
    div_le_div_of_nonneg_right hneg (le_of_lt hlog2)
  have heq : (-∑ j : Fin m, p j * Real.log (p j) / Real.log 2) =
      -(∑ j : Fin m, p j * Real.log (p j)) / Real.log 2 := by
    rw [← Finset.sum_div, neg_div]
  rw [heq]
  exact hdiv

lemma c55_tendsto_log_add_one_div :
    Filter.Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 1) / (k : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (8 / ε ^ 2) + 1, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hnn : 0 ≤ Real.log ((k : ℝ) + 1) / (k : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hk_pos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hs_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hlog_sq : Real.log ((k : ℝ) + 1) = 2 * Real.log (Real.sqrt ((k : ℝ) + 1)) := by
    have hsq : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by linarith)
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    norm_num
  have hlog_le : Real.log ((k : ℝ) + 1) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
    rw [hlog_sq]
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  have hratio_sq : (Real.log ((k : ℝ) + 1) / (k : ℝ)) ^ 2 ≤ 8 / (k : ℝ) := by
    have h1 : Real.log ((k : ℝ) + 1) / (k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) + 1) / (k : ℝ) :=
      div_le_div_of_nonneg_right hlog_le (le_of_lt hk_pos)
    have h2 : (Real.log ((k : ℝ) + 1) / (k : ℝ)) ^ 2 ≤
        (2 * Real.sqrt ((k : ℝ) + 1) / (k : ℝ)) ^ 2 := by nlinarith
    have h3 : (2 * Real.sqrt ((k : ℝ) + 1) / (k : ℝ)) ^ 2 =
        4 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have h4 : 4 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 ≤ 8 / (k : ℝ) := by
      have h4a : 4 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 ≤ (8 * (k : ℝ)) / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      have h4b : (8 * (k : ℝ)) / (k : ℝ) ^ 2 = 8 / (k : ℝ) := by
        rw [sq, mul_div_mul_right (8 : ℝ) (k : ℝ) (ne_of_gt hk_pos)]
      linarith
    linarith
  have hk_gt : 8 / ε ^ 2 < (k : ℝ) := by
    have hceil : 8 / ε ^ 2 ≤ (Nat.ceil (8 / ε ^ 2) : ℝ) := Nat.le_ceil _
    have hk_cast : (Nat.ceil (8 / ε ^ 2) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h8_lt : 8 / (k : ℝ) < ε ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hk_gt (pow_pos hε 2)
    have hcancel : ε ^ 2 * (8 / ε ^ 2) = 8 :=
      mul_div_cancel₀ _ (ne_of_gt (pow_pos hε 2))
    have h8 : 8 < ε ^ 2 * (k : ℝ) := by linarith
    calc 8 / (k : ℝ) < (ε ^ 2 * (k : ℝ)) / (k : ℝ) := div_lt_div_of_pos_right h8 hk_pos
      _ = ε ^ 2 := mul_div_cancel_right₀ _ (ne_of_gt hk_pos)
  have hsq_lt : (Real.log ((k : ℝ) + 1) / (k : ℝ)) ^ 2 < ε ^ 2 :=
    lt_of_le_of_lt hratio_sq h8_lt
  nlinarith

theorem c55_asymptotic_log_poly_vanish (a : ℕ → ℝ) (L B C D : ℝ) (N₀ : ℕ)
    (hlim : Filter.Tendsto (fun k : ℕ => a k / (k : ℝ)) Filter.atTop (nhds L))
    (hbound : ∀ k : ℕ, N₀ ≤ k → 1 ≤ k →
      a k ≤ (k : ℝ) * B + C * Real.log ((k : ℝ) + 1) + D) :
    L ≤ B := by
  have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (1 / ε) + 1, fun k hk => ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := by omega
      exact_mod_cast this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by norm_num) (le_of_lt hk_pos))]
    have hgt : 1 / ε < (k : ℝ) := by
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hmul : 1 < ε * (k : ℝ) := by
      have h := mul_lt_mul_of_pos_left hgt hε
      rwa [mul_one_div_cancel (ne_of_gt hε)] at h
    calc (1 : ℝ) / (k : ℝ) < (ε * (k : ℝ)) / (k : ℝ) := div_lt_div_of_pos_right hmul hk_pos
      _ = ε := mul_div_cancel_right₀ ε (ne_of_gt hk_pos)
  have hrhs : Filter.Tendsto
      (fun k : ℕ => B + C * (Real.log ((k : ℝ) + 1) / (k : ℝ)) + D * ((1 : ℝ) / (k : ℝ)))
      Filter.atTop (nhds B) := by
    have h1 := (tendsto_const_nhds (x := B)).add
      ((tendsto_const_nhds (x := C)).mul c55_tendsto_log_add_one_div)
    have h2 := h1.add ((tendsto_const_nhds (x := D)).mul hinv)
    simpa only [mul_zero, add_zero] using h2
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      a k / (k : ℝ) ≤
        B + C * (Real.log ((k : ℝ) + 1) / (k : ℝ)) + D * ((1 : ℝ) / (k : ℝ)) := by
    rw [Filter.eventually_atTop]
    refine ⟨max N₀ 1, fun k hk => ?_⟩
    have hkN : N₀ ≤ k := le_trans (le_max_left N₀ 1) hk
    have hk1 : 1 ≤ k := le_trans (le_max_right N₀ 1) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
    have hbk := hbound k hkN hk1
    have hdiv := div_le_div_of_nonneg_right hbk (le_of_lt hk_pos)
    have heq : ((k : ℝ) * B + C * Real.log ((k : ℝ) + 1) + D) / (k : ℝ) =
        B + C * (Real.log ((k : ℝ) + 1) / (k : ℝ)) + D * ((1 : ℝ) / (k : ℝ)) := by
      have hne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      rw [add_div, add_div, mul_div_cancel_left₀ B hne, mul_div_assoc, mul_one_div]
    rwa [heq] at hdiv
  exact le_of_tendsto_of_tendsto hlim hrhs hev

theorem c55_asymptotic_poly_card_vanish (a : ℕ → ℝ) (L B C₀ : ℝ) (p N₀ : ℕ)
    (hC₀ : 0 < C₀)
    (hlim : Filter.Tendsto (fun k : ℕ => a k / (k : ℝ)) Filter.atTop (nhds L))
    (hbound : ∀ k : ℕ, N₀ ≤ k → 1 ≤ k →
      a k ≤ (k : ℝ) * B + Real.log (C₀ * ((k : ℝ) + 1) ^ p) / Real.log 2) :
    L ≤ B := by
  refine c55_asymptotic_log_poly_vanish a L B
    ((p : ℝ) / Real.log 2) (Real.log C₀ / Real.log 2) N₀ hlim ?_
  intro k hkN hk1
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hpow : (0 : ℝ) < ((k : ℝ) + 1) ^ p := pow_pos hkpos p
  have hlog : Real.log (C₀ * ((k : ℝ) + 1) ^ p) / Real.log 2 =
      ((p : ℝ) / Real.log 2) * Real.log ((k : ℝ) + 1) + Real.log C₀ / Real.log 2 := by
    rw [Real.log_mul (ne_of_gt hC₀) (ne_of_gt hpow), Real.log_pow]
    ring
  linarith [hbound k hkN hk1]

lemma c56_shannon_le_of_doubly_stochastic {α β : Type*} [Fintype α] [Fintype β]
    (lam : α → ℝ) (mu : β → ℝ) (S : β → α → ℝ)
    (hlam : ∀ a, 0 ≤ lam a)
    (hS0 : ∀ b a, 0 ≤ S b a)
    (hSrow : ∀ b, ∑ a : α, S b a = 1)
    (hScol : ∀ a, ∑ b : β, S b a = 1)
    (hmu : ∀ b, mu b = ∑ a : α, S b a * lam a) :
    (-∑ a : α, lam a * Real.log (lam a) / Real.log 2) ≤
      (-∑ b : β, mu b * Real.log (mu b) / Real.log 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpt : ∀ b : β,
      mu b * Real.log (mu b) ≤ ∑ a : α, S b a * (lam a * Real.log (lam a)) := by
    intro b
    have hcv := Real.convexOn_mul_log.map_sum_le
      (t := Finset.univ) (w := fun a => S b a) (p := lam)
      (fun a _ => hS0 b a) (hSrow b) (fun a _ => hlam a)
    simp only [smul_eq_mul] at hcv
    simpa only [hmu b] using hcv
  have hsum : ∑ b : β, mu b * Real.log (mu b) ≤ ∑ a : α, lam a * Real.log (lam a) := by
    calc ∑ b : β, mu b * Real.log (mu b)
        ≤ ∑ b : β, ∑ a : α, S b a * (lam a * Real.log (lam a)) :=
          Finset.sum_le_sum (fun b _ => hpt b)
      _ = ∑ a : α, ∑ b : β, S b a * (lam a * Real.log (lam a)) := Finset.sum_comm
      _ = ∑ a : α, (∑ b : β, S b a) * (lam a * Real.log (lam a)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_mul]
      _ = ∑ a : α, lam a * Real.log (lam a) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [hScol a, one_mul]
  have hdiv : (∑ b : β, mu b * Real.log (mu b)) / Real.log 2 ≤
      (∑ a : α, lam a * Real.log (lam a)) / Real.log 2 :=
    div_le_div_of_nonneg_right hsum hlog2.le
  rw [← Finset.sum_div, ← Finset.sum_div]
  linarith

lemma c56_shannon_block_bound {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (d : α → ℝ) (blk : α → Fin m)
    (hd0 : ∀ a, 0 ≤ d a) (hd1 : ∑ a : α, d a = 1) :
    (-∑ a : α, d a * Real.log (d a) / Real.log 2) ≤
      Real.log (m : ℝ) / Real.log 2 +
        ∑ k : Fin m,
          (∑ a ∈ Finset.univ.filter (fun a => blk a = k), d a) *
            (Real.log ((Finset.univ.filter (fun a => blk a = k)).card : ℝ) / Real.log 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let B : Fin m → Finset α := fun k => Finset.univ.filter (fun a => blk a = k)
  let p : Fin m → ℝ := fun k => ∑ a ∈ B k, d a
  have hp0 : ∀ k, 0 ≤ p k := fun k => Finset.sum_nonneg (fun a _ => hd0 a)
  have hp1 : ∑ k : Fin m, p k = 1 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := blk) (f := d) (fun _ _ => Finset.mem_univ _)
    simpa only [B, p] using hfib.trans hd1
  have hblk : ∀ k : Fin m,
      p k * Real.log (p k) - p k * Real.log ((B k).card : ℝ) ≤
        ∑ a ∈ B k, d a * Real.log (d a) := by
    intro k
    by_cases hne : (B k).Nonempty
    · have hcard_pos : (0 : ℝ) < ((B k).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      have hcard_ne : ((B k).card : ℝ) ≠ 0 := hcard_pos.ne'
      have hw1 : ∑ _a ∈ B k, (1 / ((B k).card : ℝ)) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_ne]
      have hcv := Real.convexOn_mul_log.map_sum_le
        (t := B k) (w := fun _ => (1 / ((B k).card : ℝ))) (p := d)
        (fun _ _ => by positivity) hw1 (fun a _ => hd0 a)
      simp only [smul_eq_mul] at hcv
      have havg : ∑ a ∈ B k, (1 / ((B k).card : ℝ)) * d a = p k / ((B k).card : ℝ) := by
        rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
      have hrhs : ∑ a ∈ B k, (1 / ((B k).card : ℝ)) * (d a * Real.log (d a)) =
          (∑ a ∈ B k, d a * Real.log (d a)) / ((B k).card : ℝ) := by
        rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
      rw [havg, hrhs] at hcv
      by_cases hpk : p k = 0
      · have hzero : ∀ a ∈ B k, d a = 0 := by
          intro a ha
          have hle := Finset.single_le_sum (fun x _ => hd0 x) ha
          linarith [hd0 a]
        have hsum0 : ∑ a ∈ B k, d a * Real.log (d a) = 0 := by
          refine Finset.sum_eq_zero (fun a ha => ?_)
          rw [hzero a ha, zero_mul]
        rw [hpk, hsum0]; ring_nf; linarith
      · have hpk_pos : 0 < p k := lt_of_le_of_ne (hp0 k) (Ne.symm hpk)
        rw [Real.log_div hpk_pos.ne' hcard_ne] at hcv
        have hmul := mul_le_mul_of_nonneg_right hcv hcard_pos.le
        have hlhs_eq :
            p k / ((B k).card : ℝ) * (Real.log (p k) - Real.log ((B k).card : ℝ)) *
              ((B k).card : ℝ) = p k * Real.log (p k) - p k * Real.log ((B k).card : ℝ) := by
          field_simp [hcard_ne]
        have hrhs_eq :
            (∑ a ∈ B k, d a * Real.log (d a)) / ((B k).card : ℝ) * ((B k).card : ℝ) =
              ∑ a ∈ B k, d a * Real.log (d a) := by
          field_simp [hcard_ne]
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp only [p, hne, Finset.sum_empty, zero_mul, sub_zero, le_refl]
  have hsum_all :
      ∑ k : Fin m, (p k * Real.log (p k) - p k * Real.log ((B k).card : ℝ)) ≤
        ∑ a : α, d a * Real.log (d a) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := blk) (f := fun a => d a * Real.log (d a)) (fun _ _ => Finset.mem_univ _)
    calc ∑ k : Fin m, (p k * Real.log (p k) - p k * Real.log ((B k).card : ℝ))
        ≤ ∑ k : Fin m, ∑ a ∈ B k, d a * Real.log (d a) :=
          Finset.sum_le_sum (fun k _ => hblk k)
      _ = ∑ a : α, d a * Real.log (d a) := hfib
  rw [Finset.sum_sub_distrib] at hsum_all
  have hsh := c55_shannon_le_log2_card hm p hp0 hp1
  have hdiv :
      (∑ k : Fin m, p k * Real.log (p k)) / Real.log 2 -
        (∑ k : Fin m, p k * Real.log ((B k).card : ℝ)) / Real.log 2 ≤
      (∑ a : α, d a * Real.log (d a)) / Real.log 2 := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hsum_all hlog2.le
  rw [← Finset.sum_div] at hsh ⊢
  have hterm : (∑ k : Fin m, p k * Real.log ((B k).card : ℝ)) / Real.log 2 =
      ∑ k : Fin m, p k * (Real.log ((B k).card : ℝ) / Real.log 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  linarith

lemma c56_hermitian_entropy_le_diag_shannon {α : Type*} [Fintype α] [DecidableEq α]
    (H V : Matrix α α ℂ) (hH : H.IsHermitian)
    (hH0 : ∀ a, 0 ≤ hH.eigenvalues a)
    (hV1 : V.conjTranspose * V = 1) (hV2 : V * V.conjTranspose = 1) :
    (-∑ a : α, hH.eigenvalues a * Real.log (hH.eigenvalues a) / Real.log 2) ≤
      (-∑ b : α, ((V.conjTranspose * H * V) b b).re *
        Real.log (((V.conjTranspose * H * V) b b).re) / Real.log 2) := by
  let U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
  have hU1 : U.conjTranspose * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hU2 : U * U.conjTranspose = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  have hspec : H = U * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) * U.conjTranspose := by
    have hs := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  let W : Matrix α α ℂ := V.conjTranspose * U
  have hW1 : W.conjTranspose * W = 1 := by
    calc W.conjTranspose * W
        = U.conjTranspose * (V * V.conjTranspose) * U := by
            simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U.conjTranspose * U := by rw [hV2, Matrix.mul_one]
      _ = 1 := hU1
  have hW2 : W * W.conjTranspose = 1 := by
    calc W * W.conjTranspose
        = V.conjTranspose * (U * U.conjTranspose) * V := by
            simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = V.conjTranspose * V := by rw [hU2, Matrix.mul_one]
      _ = 1 := hV1
  let S : α → α → ℝ := fun b a => Complex.normSq (W b a)
  have hS0 : ∀ b a, 0 ≤ S b a := fun b a => Complex.normSq_nonneg _
  have hSrow : ∀ b, ∑ a : α, S b a = 1 := by
    intro b
    have h1 : (W * W.conjTranspose) b b = 1 := by rw [hW2, Matrix.one_apply_eq]
    have h2 : ((W * W.conjTranspose) b b).re = 1 := by rw [h1]; simp
    rw [Matrix.mul_apply] at h2
    simp only [Matrix.conjTranspose_apply, Complex.re_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hm : W b a * star (W b a) = (Complex.normSq (W b a) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    simp only [S, hm, Complex.ofReal_re]
  have hScol : ∀ a, ∑ b : α, S b a = 1 := by
    intro a
    have h1 : (W.conjTranspose * W) a a = 1 := by rw [hW1, Matrix.one_apply_eq]
    have h2 : ((W.conjTranspose * W) a a).re = 1 := by rw [h1]; simp
    rw [Matrix.mul_apply] at h2
    simp only [Matrix.conjTranspose_apply, Complex.re_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hm : star (W b a) * W b a = (Complex.normSq (W b a) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    simp only [S, hm, Complex.ofReal_re]
  have hmu : ∀ b, ((V.conjTranspose * H * V) b b).re = ∑ a : α, S b a * hH.eigenvalues a := by
    intro b
    have hVH : V.conjTranspose * H * V =
        W * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) * W.conjTranspose := by
      conv_lhs => rw [hspec]
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hVH, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hm : W b a * (hH.eigenvalues a : ℂ) * star (W b a) =
        ((Complex.normSq (W b a) * hH.eigenvalues a : ℝ) : ℂ) := by
      rw [mul_right_comm, Complex.star_def, Complex.mul_conj]
      push_cast; ring
    simp only [S, hm, Complex.ofReal_re]
  exact c56_shannon_le_of_doubly_stochastic hH.eigenvalues
    (fun b => ((V.conjTranspose * H * V) b b).re) S hH0 hS0 hSrow hScol hmu

theorem c56_hermitian_entropy_le_block_rank {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 1 ≤ m)
    (H V : Matrix α α ℂ) (hH : H.IsHermitian)
    (hH0 : ∀ a, 0 ≤ hH.eigenvalues a) (hHtr : (H.trace).re = 1)
    (hV1 : V.conjTranspose * V = 1) (hV2 : V * V.conjTranspose = 1)
    (blk : α → Fin m) :
    (-∑ a : α, hH.eigenvalues a * Real.log (hH.eigenvalues a) / Real.log 2) ≤
      Real.log (m : ℝ) / Real.log 2 +
        ∑ k : Fin m,
          (∑ b ∈ Finset.univ.filter (fun b => blk b = k),
            ((V.conjTranspose * H * V) b b).re) *
            (Real.log ((Finset.univ.filter (fun b => blk b = k)).card : ℝ) / Real.log 2) := by
  let d : α → ℝ := fun b => ((V.conjTranspose * H * V) b b).re
  have h1 := c56_hermitian_entropy_le_diag_shannon H V hH hH0 hV1 hV2
  have hd0 : ∀ b, 0 ≤ d b := by
    intro b
    let U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
    have hspec : H = U * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) * U.conjTranspose := by
      have hs := hH.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
    let W : Matrix α α ℂ := V.conjTranspose * U
    have hVH : V.conjTranspose * H * V =
        W * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) * W.conjTranspose := by
      conv_lhs => rw [hspec]
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hmu : d b = ∑ a : α, Complex.normSq (W b a) * hH.eigenvalues a := by
      dsimp only [d]
      rw [hVH, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hm' : W b a * (hH.eigenvalues a : ℂ) * star (W b a) =
          ((Complex.normSq (W b a) * hH.eigenvalues a : ℝ) : ℂ) := by
        rw [mul_right_comm, Complex.star_def, Complex.mul_conj]
        push_cast; ring
      rw [hm', Complex.ofReal_re]
    rw [hmu]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (Complex.normSq_nonneg _) (hH0 a))
  have hd1 : ∑ b : α, d b = 1 := by
    have htr : (V.conjTranspose * H * V).trace = H.trace := by
      rw [Matrix.trace_mul_cycle, hV2, Matrix.one_mul]
    have hre : ((V.conjTranspose * H * V).trace).re = 1 := by
      rw [htr, hHtr]
    simpa only [d, Matrix.trace, Matrix.diag, Complex.re_sum] using hre
  exact h1.trans (c56_shannon_block_bound hm d blk hd0 hd1)

lemma c56_D02_D13_crofton_bound_of_flag_sum (n : ℕ) (S_sing S01 S12 : ℝ)
    (hsing : S_sing ≤ 4 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) + 6 * (n : ℝ))
    (h01 : S01 ≤ 2 * (n : ℝ)) (h12 : S12 ≤ 2 * (n : ℝ)) :
    (1 - Real.sqrt 2 / 2) * S_sing + (Real.sqrt 2 - 1) * (S01 + S12) ≤
      (n : ℝ) * (2 + Real.sqrt 2) + Real.log (1 * ((n : ℝ) + 1) ^ 2) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by nlinarith
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by nlinarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  rw [Nat.cast_add, Nat.cast_one] at hsing
  have hlog_eq : Real.log (1 * ((n : ℝ) + 1) ^ 2) / Real.log 2 =
      2 * (Real.log ((n : ℝ) + 1) / Real.log 2) := by
    rw [one_mul, Real.log_pow, Nat.cast_ofNat]; ring
  rw [hlog_eq]
  have h1 := mul_le_mul_of_nonneg_left hsing hw1
  have h2 := mul_le_mul_of_nonneg_left (show S01 + S12 ≤ 4 * (n : ℝ) by linarith) hw2
  have h3 := mul_le_mul_of_nonneg_right (show 4 * (1 - Real.sqrt 2 / 2) ≤ 2 by linarith) hlog_nn
  have halg : (1 - Real.sqrt 2 / 2) * (4 * (Real.log ((n : ℝ) + 1) / Real.log 2) + 6 * (n : ℝ)) +
      (Real.sqrt 2 - 1) * (4 * (n : ℝ)) =
      (n : ℝ) * (2 + Real.sqrt 2) + 4 * (1 - Real.sqrt 2 / 2) * (Real.log ((n : ℝ) + 1) / Real.log 2) := by
    ring
  linarith

lemma c56_regSquareCroftonPrice_le_two_add_sqrt_two {dim : Fin 4 → ℕ}
    (T : Tensor 4 dim) (hT : T ≠ 0)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      squareCroftonSup (tensorPow4 T n) ≤
        (n : ℝ) * (2 + Real.sqrt 2) + Real.log (1 * ((n : ℝ) + 1) ^ 2) / Real.log 2) :
    qte_regSquareCroftonPrice T ≤ 2 + Real.sqrt 2 :=
  c55_asymptotic_poly_card_vanish
    (fun k => squareCroftonSup (tensorPow4 T k))
    (qte_regSquareCroftonPrice T) (2 + Real.sqrt 2) 1 2 1
    (by norm_num) (qte_reg_exists hT) (fun k _ hk => hbound k hk)

lemma c57_flag_unitary_exists {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (A : Matrix α α ℂ) (hA : IsUnit A.det) (w : α → Fin (n + 1)) :
    ∃ (V : Matrix α α ℂ) (blk : α → Fin (n + 1)),
      V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1 ∧
      (∀ k : Fin (n + 1),
        (Finset.univ.filter (fun a => blk a = k)).card ≤
        (Finset.univ.filter (fun x => w x = k)).card) ∧
      (∀ y x : α, (blk y).1 < (w x).1 → (V.conjTranspose * A) y x = 0) := by
  classical
  let colA : α → EuclideanSpace ℂ α := fun x => WithLp.toLp 2 (fun z => A z x)
  let F : ℕ → Submodule ℂ (EuclideanSpace ℂ α) := fun k =>
    Submodule.span ℂ (colA '' {x : α | k ≤ (w x).1})
  let W : Fin (n + 1) → Submodule ℂ (EuclideanSpace ℂ α) := fun k =>
    F k.1 ⊓ (F (k.1 + 1))ᗮ
  have hF_anti : ∀ {j k : ℕ}, j ≤ k → F k ≤ F j := fun hjk => by
    apply Submodule.span_mono
    intro v hv
    rcases hv with ⟨x, hx, rfl⟩
    exact ⟨x, le_trans hjk hx, rfl⟩
  have hF0 : F 0 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
    have hv_eq : v = ∑ x : α, (A⁻¹.mulVec v.ofLp x) • colA x := by
      ext z
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, colA]
      have h1 : ∑ x : α, A⁻¹.mulVec v.ofLp x * A z x = (A * A⁻¹).mulVec v.ofLp z := by
        rw [← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [h1, hmul, Matrix.one_mulVec]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, Nat.zero_le _, rfl⟩)
  have hFn : F (n + 1) = ⊥ := by
    rw [eq_bot_iff]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨x, hx, rfl⟩
    exact False.elim (Nat.not_le_of_lt (w x).2 hx)
  have hF_split : ∀ k : Fin (n + 1), F k.1 = W k ⊔ F (k.1 + 1) := by
    intro k
    apply le_antisymm
    · intro v hv
      have htop : v ∈ F (k.1 + 1) ⊔ (F (k.1 + 1))ᗮ := by
        rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨u, hu, r, hr, rfl⟩
      have hrF : r ∈ F k.1 := by
        have huF : u ∈ F k.1 := hF_anti (Nat.le_succ k.1) hu
        have hsub : u + r - u ∈ F k.1 := Submodule.sub_mem _ hv huF
        simpa only [add_sub_cancel_left] using hsub
      exact Submodule.mem_sup.mpr ⟨r, ⟨hrF, hr⟩, u, hu, add_comm r u⟩
    · exact sup_le inf_le_left (hF_anti (Nat.le_succ k.1))
  have hW_disj : ∀ k : Fin (n + 1), W k ⊓ F (k.1 + 1) = ⊥ := by
    intro k
    rw [eq_bot_iff]
    intro v hv
    have h0 : inner ℂ v v = 0 := hv.1.2 v hv.2
    exact inner_self_eq_zero.mp h0
  have hfr_step : ∀ k : Fin (n + 1),
      Module.finrank ℂ (F k.1) = Module.finrank ℂ (W k) + Module.finrank ℂ (F (k.1 + 1)) := by
    intro k
    have h := Submodule.finrank_sup_add_finrank_inf_eq (W k) (F (k.1 + 1))
    rw [← hF_split k, hW_disj k, finrank_bot, add_zero] at h
    exact h
  have hfr_sum : ∑ k : Fin (n + 1), Module.finrank ℂ (W k) = Fintype.card α := by
    have htel : ∀ m : ℕ, m ≤ n + 1 →
        (∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k => k.1 < m),
          Module.finrank ℂ (W k)) + Module.finrank ℂ (F m) = Module.finrank ℂ (F 0) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_add]
      | succ m ih =>
        intro hm
        have hm' : m ≤ n + 1 := Nat.le_of_succ_le hm
        let km : Fin (n + 1) := ⟨m, hm⟩
        have hfilt : (Finset.univ : Finset (Fin (n + 1))).filter (fun k => k.1 < m + 1) =
            insert km ((Finset.univ : Finset (Fin (n + 1))).filter (fun k => k.1 < m)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, km, Fin.ext_iff]
          omega
        have hnotmem : km ∉ (Finset.univ : Finset (Fin (n + 1))).filter (fun k => k.1 < m) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, km, lt_self_iff_false, not_false_eq_true]
        rw [hfilt, Finset.sum_insert hnotmem]
        have hstep : Module.finrank ℂ (F m) = Module.finrank ℂ (W km) + Module.finrank ℂ (F (m + 1)) :=
          hfr_step km
        have hih := ih hm'
        omega
    have hfull := htel (n + 1) le_rfl
    have hfilt_all : (Finset.univ : Finset (Fin (n + 1))).filter (fun k => k.1 < n + 1) = Finset.univ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, k.2]
    rw [hfilt_all, hFn, finrank_bot, add_zero, hF0, finrank_top, finrank_euclideanSpace] at hfull
    exact hfull
  let I := Σ k : Fin (n + 1), Fin (Module.finrank ℂ (W k))
  have hcardI : Fintype.card I = Fintype.card α := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin]
    exact hfr_sum
  let e : I ≃ α := Fintype.equivOfCardEq hcardI
  let b : ∀ k : Fin (n + 1), OrthonormalBasis (Fin (Module.finrank ℂ (W k))) ℂ (W k) :=
    fun k => stdOrthonormalBasis ℂ (W k)
  let vecI : I → EuclideanSpace ℂ α := fun p => (b p.1 p.2 : EuclideanSpace ℂ α)
  let vec : α → EuclideanSpace ℂ α := fun a => vecI (e.symm a)
  let V : Matrix α α ℂ := Matrix.of fun z a => (vec a).ofLp z
  let blk : α → Fin (n + 1) := fun a => (e.symm a).1
  have hvec_mem : ∀ a : α, vec a ∈ W (blk a) := fun a => (b (e.symm a).1 (e.symm a).2).2
  have hV_inner : ∀ y : α, ∀ u : EuclideanSpace ℂ α,
      ∑ z : α, star (V z y) * u.ofLp z = inner ℂ (vec y) u := by
    intro y u
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [V, Matrix.of_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]
  have hV1 : V.conjTranspose * V = 1 := by
    ext y₁ y₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ z : α, V.conjTranspose y₁ z * V z y₂ = inner ℂ (vec y₁) (vec y₂) := by
      simpa only [Matrix.conjTranspose_apply, V, Matrix.of_apply] using hV_inner y₁ (vec y₂)
    rw [hsum]
    rcases hp₁ : e.symm y₁ with ⟨k₁, i₁⟩
    rcases hp₂ : e.symm y₂ with ⟨k₂, i₂⟩
    have hv1_eq : vec y₁ = (b k₁ i₁ : EuclideanSpace ℂ α) := by
      change vecI (e.symm y₁) = vecI ⟨k₁, i₁⟩
      rw [hp₁]
    have hv2_eq : vec y₂ = (b k₂ i₂ : EuclideanSpace ℂ α) := by
      change vecI (e.symm y₂) = vecI ⟨k₂, i₂⟩
      rw [hp₂]
    by_cases h12 : y₁ = y₂
    · subst h12
      simp only [↓reduceIte]
      rw [hv1_eq]
      have h1 : ‖(b k₁) i₁‖ = 1 := (b k₁).orthonormal.1 i₁
      have h2 : inner ℂ ((b k₁) i₁) ((b k₁) i₁) = ((‖(b k₁) i₁‖ : ℂ) ^ 2) :=
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((b k₁) i₁)
      have hinner : inner ℂ (b k₁ i₁ : EuclideanSpace ℂ α) (b k₁ i₁ : EuclideanSpace ℂ α) =
          inner ℂ ((b k₁) i₁) ((b k₁) i₁) := rfl
      rw [hinner, h2, h1]
      norm_num
    · simp only [h12, ↓reduceIte]
      by_cases hk : k₁ = k₂
      · subst hk
        have hne : i₁ ≠ i₂ := by
          intro hi
          subst hi
          exact h12 (e.symm.injective (hp₁.trans hp₂.symm))
        rw [hv1_eq, hv2_eq]
        exact (b k₁).orthonormal.2 hne
      · have hblk1 : blk y₁ = k₁ := by change (e.symm y₁).1 = k₁; rw [hp₁]
        have hblk2 : blk y₂ = k₂ := by change (e.symm y₂).1 = k₂; rw [hp₂]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
        · have hm1 : vec y₁ ∈ (F (k₁.1 + 1))ᗮ := by
            have h := (hvec_mem y₁).2; rw [hblk1] at h; exact h
          have hm2 : vec y₂ ∈ F (k₁.1 + 1) := by
            have h := (hvec_mem y₂).1; rw [hblk2] at h; exact hF_anti hlt h
          rw [← inner_conj_symm, hm1 (vec y₂) hm2, map_zero]
        · have hm2 : vec y₂ ∈ (F (k₂.1 + 1))ᗮ := by
            have h := (hvec_mem y₂).2; rw [hblk2] at h; exact h
          have hm1 : vec y₁ ∈ F (k₂.1 + 1) := by
            have h := (hvec_mem y₁).1; rw [hblk1] at h; exact hF_anti hgt h
          exact hm2 (vec y₁) hm1
  have hV2 : V * V.conjTranspose = 1 := mul_eq_one_comm.mp hV1
  refine ⟨V, blk, hV1, hV2, ?_, ?_⟩
  · intro k
    have hcard_blk : (Finset.univ.filter (fun a => blk a = k)).card = Module.finrank ℂ (W k) := by
      let emb : Fin (Module.finrank ℂ (W k)) ↪ α :=
        ⟨fun i => e ⟨k, i⟩,
         fun i₁ i₂ h => eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2⟩
      have h1 : Finset.univ.filter (fun a => blk a = k) = Finset.univ.map emb := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, blk]
        constructor
        · intro hk
          rcases hp : e.symm a with ⟨k', i⟩
          simp only [hp] at hk
          subst hk
          refine ⟨i, ?_⟩
          change e ⟨k', i⟩ = a
          rw [← hp, Equiv.apply_symm_apply]
        · rintro ⟨i, hi⟩
          have ha : e ⟨k, i⟩ = a := hi
          rw [← ha, Equiv.symm_apply_apply]
      rw [h1, Finset.card_map, Finset.card_fin]
    rw [hcard_blk]
    let S_k : Submodule ℂ (EuclideanSpace ℂ α) :=
      Submodule.span ℂ (colA '' {x : α | w x = k})
    have hF_le : F k.1 ≤ F (k.1 + 1) ⊔ S_k := by
      refine Submodule.span_le.mpr ?_
      rintro v ⟨x, hx, rfl⟩
      have hx' : k.1 ≤ (w x).1 := hx
      by_cases hgt : k.1 + 1 ≤ (w x).1
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, hgt, rfl⟩)
      · have heq : w x = k := Fin.ext (by omega)
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, heq, rfl⟩)
    have hfr_sup := Submodule.finrank_sup_add_finrank_inf_eq (F (k.1 + 1)) S_k
    have hfr_mono : Module.finrank ℂ (F k.1) ≤ Module.finrank ℂ (F (k.1 + 1) ⊔ S_k : Submodule ℂ (EuclideanSpace ℂ α)) :=
      Submodule.finrank_mono hF_le
    have hSk_le : Module.finrank ℂ S_k ≤ (Finset.univ.filter (fun x => w x = k)).card := by
      have hset : colA '' {x : α | w x = k} = ↑((Finset.univ.filter (fun x => w x = k)).image colA) := by
        ext v
        simp only [Set.mem_image, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and]
      rw [show S_k = Submodule.span ℂ (↑((Finset.univ.filter (fun x => w x = k)).image colA) : Set (EuclideanSpace ℂ α)) from by
        simp only [S_k, hset]]
      have hcard_img : ((Finset.univ.filter (fun x => w x = k)).image colA).card ≤
          (Finset.univ.filter (fun x => w x = k)).card := Finset.card_image_le
      exact le_trans (finrank_span_le_card _)
        (le_trans (le_of_eq (congrArg Finset.card (by
          ext v
          simp only [Set.mem_toFinset, Finset.mem_coe]))) hcard_img)
    have hstep := hfr_step k
    omega
  · intro y x hlt
    rw [Matrix.mul_apply]
    have hsum : ∑ z : α, V.conjTranspose y z * A z x = inner ℂ (vec y) (colA x) := by
      simpa only [Matrix.conjTranspose_apply, colA] using hV_inner y (colA x)
    rw [hsum]
    have hv1 : vec y ∈ (F ((blk y).1 + 1))ᗮ := (hvec_mem y).2
    have hv2 : colA x ∈ F ((blk y).1 + 1) := Submodule.subset_span ⟨x, hlt, rfl⟩
    rw [← inner_conj_symm, hv1 (colA x) hv2, map_zero]

def c57_dSum : Fin 4 → ℕ := fun s => dimD02 s + dimD13 s

def c57_D02_D13 : Tensor 4 c57_dSum := directSum D02 D13

def c57_isSing (s : Fin 4) (v : Fin (c57_dSum s)) : Bool :=
  match s with
  | ⟨0, _⟩ => decide (v.1 = 2)
  | ⟨1, _⟩ => decide (v.1 = 0)
  | ⟨2, _⟩ => decide (v.1 = 2)
  | ⟨3, _⟩ => decide (v.1 = 0)

def c57_singWeight (s : Fin 4) (n : ℕ) (x : Fin (powDim4 c57_dSum n s)) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (fun j : Fin n => c57_isSing s (c41_powIdxEquiv c57_dSum n s x j) = true)).card,
    Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp only [Finset.card_univ, Fintype.card_fin, le_refl]))⟩

lemma c57_D02_ne_zero : D02 ≠ 0 := by
  intro h
  have h0 : D02 (fun s => ⟨0, by fin_cases s <;> decide⟩) = 0 := congrFun h _
  simp only [D02, ↓reduceIte] at h0
  exact one_ne_zero h0

lemma c57_D13_ne_zero : D13 ≠ 0 := by
  intro h
  have h0 : D13 (fun s => ⟨0, by fin_cases s <;> decide⟩) = 0 := congrFun h _
  simp only [D13, ↓reduceIte] at h0
  exact one_ne_zero h0

lemma c57_D02_D13_ne_zero : c57_D02_D13 ≠ 0 :=
  c40_directSum_ne_zero D02 D13 c57_D02_ne_zero

lemma c57_support_sing_pair (v : (s : Fin 4) → Fin (c57_dSum s)) (hv : c57_D02_D13 v ≠ 0) :
    (c57_isSing 0 (v 0) = true ↔ c57_isSing 1 (v 1) = false) ∧
    (c57_isSing 2 (v 2) = true ↔ c57_isSing 3 (v 3) = false) := by
  simp only [c57_D02_D13, directSum] at hv
  split_ifs at hv with h₁ h₂
  · have h0 := h₁ 0; have h1 := h₁ 1; have h2 := h₁ 2; have h3 := h₁ 3
    simp only [dimD02, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    simp only [c57_isSing, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor <;> omega
  · have h0 := h₂ 0; have h1 := h₂ 1; have h2 := h₂ 2; have h3 := h₂ 3
    have hb0 := (v 0).2; have hb1 := (v 1).2; have hb2 := (v 2).2; have hb3 := (v 3).2
    simp only [c57_dSum, dimD02, dimD13, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 hb0 hb1 hb2 hb3
    simp only [c57_isSing, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor <;> omega
  · exact False.elim (hv rfl)

lemma c57_support_weight_sum (n : ℕ) (idx : (s : Fin 4) → Fin (powDim4 c57_dSum n s))
    (hidx : tensorPow4 c57_D02_D13 n idx ≠ 0) :
    (c57_singWeight 0 n (idx 0)).1 + (c57_singWeight 1 n (idx 1)).1 = n ∧
    (c57_singWeight 2 n (idx 2)).1 + (c57_singWeight 3 n (idx 3)).1 = n := by
  rw [c41_tensorPow_apply] at hidx
  have hall : ∀ j : Fin n,
      c57_D02_D13 (fun s => c41_powIdxEquiv c57_dSum n s (idx s) j) ≠ 0 := by
    intro j hj
    exact hidx (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  constructor
  · have hfilt : Finset.univ.filter (fun j : Fin n =>
        c57_isSing 1 (c41_powIdxEquiv c57_dSum n 1 (idx 1) j) = true) =
        Finset.univ.filter (fun j : Fin n =>
        ¬ (c57_isSing 0 (c41_powIdxEquiv c57_dSum n 0 (idx 0) j) = true)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hp := (c57_support_sing_pair _ (hall j)).1
      cases hc : c57_isSing 1 (c41_powIdxEquiv c57_dSum n 1 (idx 1) j) <;>
        cases hc0 : c57_isSing 0 (c41_powIdxEquiv c57_dSum n 0 (idx 0) j) <;>
        simp_all
    simp only [c57_singWeight]
    rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  · have hfilt : Finset.univ.filter (fun j : Fin n =>
        c57_isSing 3 (c41_powIdxEquiv c57_dSum n 3 (idx 3) j) = true) =
        Finset.univ.filter (fun j : Fin n =>
        ¬ (c57_isSing 2 (c41_powIdxEquiv c57_dSum n 2 (idx 2) j) = true)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hp := (c57_support_sing_pair _ (hall j)).2
      cases hc : c57_isSing 3 (c41_powIdxEquiv c57_dSum n 3 (idx 3) j) <;>
        cases hc2 : c57_isSing 2 (c41_powIdxEquiv c57_dSum n 2 (idx 2) j) <;>
        simp_all
    simp only [c57_singWeight]
    rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

lemma c57_subspace_unitary_exists {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : IsUnit A.det) (S : Finset α) :
    ∃ (V : Matrix α α ℂ) (T : Finset α),
      V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1 ∧
      T.card ≤ S.card ∧
      (∀ y : α, y ∉ T → ∀ x ∈ S, (V.conjTranspose * A) y x = 0) := by
  let w : α → Fin 2 := fun x => if x ∈ S then ⟨1, by omega⟩ else ⟨0, by omega⟩
  rcases c57_flag_unitary_exists (n := 1) A hA w with ⟨V, blk, hV1, hV2, hcard, hvan⟩
  let T : Finset α := Finset.univ.filter (fun a => blk a = ⟨1, by omega⟩)
  refine ⟨V, T, hV1, hV2, ?_, ?_⟩
  · have hwS : Finset.univ.filter (fun x => w x = ⟨1, by omega⟩) = S := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
      by_cases hx : x ∈ S
      · constructor
        · intro _; exact hx
        · intro _; simp only [hx, ↓reduceIte]
      · constructor
        · intro h
          simp only [hx, ↓reduceIte, Fin.mk.injEq] at h
          omega
        · intro h; exact False.elim (hx h)
    have hc := hcard ⟨1, by omega⟩
    rw [hwS] at hc
    exact hc
  · intro y hy x hx
    apply hvan y x
    have hy0 : (blk y).1 = 0 := by
      have hne : blk y ≠ ⟨1, by omega⟩ := by
        intro heq
        exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, heq⟩)
      have hlt := (blk y).2
      have hval : (blk y).1 ≠ 1 := fun hv => hne (Fin.ext hv)
      omega
    have hx1 : (w x).1 = 1 := by
      simp only [w, hx, ↓reduceIte]
    omega

lemma c57_card_bool_weight {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Bool)
    (hT : (Finset.univ.filter (fun a => P a = true)).card = 1)
    (hF : (Finset.univ.filter (fun a => P a = false)).card = 2) :
    ∀ (n m : ℕ),
      (Finset.univ.filter (fun f : Fin n → α =>
        (Finset.univ.filter (fun j : Fin n => P (f j) = true)).card = m)).card =
      Nat.choose n m * 2 ^ (n - m) := by
  intro n
  induction n with
  | zero =>
    have hcard0 : ∀ f : Fin 0 → α,
        (Finset.univ.filter (fun j : Fin 0 => P (f j) = true)).card = 0 :=
      fun f => Nat.eq_zero_of_le_zero
        (le_trans (Finset.card_filter_le _ _) (by simp only [Finset.card_univ, Fintype.card_fin, le_refl]))
    intro m
    cases m with
    | zero =>
      have hfilt : (Finset.univ.filter (fun f : Fin 0 → α =>
          (Finset.univ.filter (fun j : Fin 0 => P (f j) = true)).card = 0)) = Finset.univ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard0 f]
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp only [pow_zero, Nat.choose_self, Nat.sub_self, mul_one]
    | succ m =>
      have hne : ∀ f : Fin 0 → α,
          ¬ ((Finset.univ.filter (fun j : Fin 0 => P (f j) = true)).card = m + 1) := by
        intro f
        rw [hcard0 f]
        omega
      simp only [hne, Finset.filter_false, Finset.card_empty]
      rw [Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ m), zero_mul]
  | succ n ih =>
    intro m
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun f => (f 0, fun j => f j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          funext i
          refine Fin.cases ?_ ?_ i
          · exact Fin.cons_zero _ _
          · intro j; exact Fin.cons_succ _ _ j
        right_inv := fun p => by
          rcases p with ⟨a, g⟩
          dsimp only
          simp only [Fin.cons_zero, Fin.cons_succ] }
    have hcnt : ∀ f : Fin (n + 1) → α,
        (Finset.univ.filter (fun j : Fin (n + 1) => P (f j) = true)).card =
        (if P (f 0) = true then 1 else 0) +
        (Finset.univ.filter (fun j : Fin n => P (f j.succ) = true)).card := by
      intro f
      rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
    have hmap : ∀ (S : Finset (α × (Fin n → α))),
        (Finset.univ.filter (fun f : Fin (n + 1) → α => e f ∈ S)).card = S.card := by
      intro S
      have heq : S = (Finset.univ.filter (fun f : Fin (n + 1) → α => e f ∈ S)).map e.toEmbedding := by
        ext p
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hp
          refine ⟨e.symm p, ?_, ?_⟩
          · rw [Equiv.apply_symm_apply]; exact hp
          · exact Equiv.apply_symm_apply e p
        · rintro ⟨f, hf, hfp⟩
          have hfp' : e f = p := hfp
          rw [← hfp']
          exact hf
      have hcard := congrArg Finset.card heq
      rw [Finset.card_map] at hcard
      exact hcard.symm
    let A_T : Finset α := Finset.univ.filter (fun a => P a = true)
    let A_F : Finset α := Finset.univ.filter (fun a => P a = false)
    let B : ℕ → Finset (Fin n → α) := fun r =>
      Finset.univ.filter (fun g : Fin n → α =>
        (Finset.univ.filter (fun j : Fin n => P (g j) = true)).card = r)
    cases m with
    | zero =>
      have hfilt : Finset.univ.filter (fun f : Fin (n + 1) → α =>
          (Finset.univ.filter (fun j : Fin (n + 1) => P (f j) = true)).card = 0) =
          Finset.univ.filter (fun f : Fin (n + 1) → α => e f ∈ A_F ×ˢ B 0) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, A_F, B, hcnt f]
        change (if P (f 0) = true then 1 else 0) +
            (Finset.univ.filter (fun j : Fin n => P (f j.succ) = true)).card = 0 ↔
            P (f 0) = false ∧ (Finset.univ.filter (fun j : Fin n => P (f j.succ) = true)).card = 0
        cases P (f 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, true_and]
        · simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false]
          omega
      rw [hfilt, hmap, Finset.card_product]
      dsimp only [A_F, B]
      rw [hF, ih 0]
      simp only [Nat.choose_zero_right, Nat.sub_zero]
      ring
    | succ k =>
      have hdisj : Disjoint (A_T ×ˢ B k) (A_F ×ˢ B (k + 1)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, A_T, A_F] at hp1 hp2
        rw [hp1.1] at hp2
        exact Bool.noConfusion hp2.1
      have hfilt : Finset.univ.filter (fun f : Fin (n + 1) → α =>
          (Finset.univ.filter (fun j : Fin (n + 1) => P (f j) = true)).card = k + 1) =
          Finset.univ.filter (fun f : Fin (n + 1) → α => e f ∈ (A_T ×ˢ B k) ∪ (A_F ×ˢ B (k + 1))) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_product, A_T, A_F, B, hcnt f]
        change (if P (f 0) = true then 1 else 0) +
            (Finset.univ.filter (fun j : Fin n => P (f j.succ) = true)).card = k + 1 ↔
            (P (f 0) = true ∧ (Finset.univ.filter (fun j : Fin n => P (f j.succ) = true)).card = k) ∨
            (P (f 0) = false ∧ (Finset.univ.filter (fun j : Fin n => P (f j.succ) = true)).card = k + 1)
        cases P (f 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, false_and, false_or, true_and]
        · simp only [↓reduceIte, Bool.true_eq_false, false_and, or_false, true_and]
          exact ⟨fun h => by omega, fun h => by omega⟩
      rw [hfilt, hmap, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
      dsimp only [A_T, A_F, B]
      rw [hT, hF, ih k, ih (k + 1)]
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [Nat.choose_succ_succ, hsub, one_mul]
      have hterm : 2 * (Nat.choose n (k + 1) * 2 ^ (n - (k + 1))) =
          Nat.choose n (k + 1) * 2 ^ (n - k) := by
        by_cases hkn : k < n
        · have hexp : n - k = (n - (k + 1)) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        · have hcz : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hcz]
          ring
      rw [hterm]
      ring

lemma c57_isSing_card (s : Fin 4) :
    (Finset.univ.filter (fun v : Fin (c57_dSum s) => c57_isSing s v = true)).card = 1 ∧
    (Finset.univ.filter (fun v : Fin (c57_dSum s) => c57_isSing s v = false)).card = 2 := by
  fin_cases s <;> decide

lemma c57_card_singWeight_eq (s : Fin 4) (n : ℕ) (k : Fin (n + 1)) :
    (Finset.univ.filter (fun x : Fin (powDim4 c57_dSum n s) =>
      c57_singWeight s n x = k)).card = Nat.choose n k.1 * 2 ^ (n - k.1) := by
  let e := c41_powIdxEquiv c57_dSum n s
  have h1 : Finset.univ.filter (fun f : Fin n → Fin (c57_dSum s) =>
      (Finset.univ.filter (fun j : Fin n => c57_isSing s (f j) = true)).card = k.1) =
      (Finset.univ.filter (fun x : Fin (powDim4 c57_dSum n s) =>
        c57_singWeight s n x = k)).map e.toEmbedding := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, c57_singWeight,
      Fin.ext_iff]
    constructor
    · intro hf
      refine ⟨e.symm f, ?_, ?_⟩
      · show (Finset.univ.filter (fun j : Fin n => c57_isSing s (e (e.symm f) j) = true)).card = k.1
        rw [Equiv.apply_symm_apply]
        exact hf
      · exact Equiv.apply_symm_apply e f
    · rintro ⟨x, hx, hxf⟩
      have hxf' : e x = f := hxf
      rw [← hxf']
      exact hx
  rw [← c57_card_bool_weight (c57_isSing s) (c57_isSing_card s).1 (c57_isSing_card s).2 n k.1,
    h1, Finset.card_map]

lemma c57_flag_contract_vanish_01 (n : ℕ)
    (B : (s : Fin 4) → Matrix (Fin (powDim4 c57_dSum n s)) (Fin (powDim4 c57_dSum n s)) ℂ)
    (blk : (s : Fin 4) → Fin (powDim4 c57_dSum n s) → Fin (n + 1))
    (hvan : ∀ (s : Fin 4) (y x : Fin (powDim4 c57_dSum n s)),
      (blk s y).1 < (c57_singWeight s n x).1 → B s y x = 0)
    (y : (s : Fin 4) → Fin (powDim4 c57_dSum n s))
    (hy : (blk 0 (y 0)).1 + (blk 1 (y 1)).1 < n) :
    ∑ x : (s : Fin 4) → Fin (powDim4 c57_dSum n s),
      (∏ s : Fin 4, B s (y s) (x s)) * tensorPow4 c57_D02_D13 n x = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : tensorPow4 c57_D02_D13 n x = 0
  · rw [hx, mul_zero]
  · have hsum := (c57_support_weight_sum n x hx).1
    have hprod : ∏ s : Fin 4, B s (y s) (x s) = 0 := by
      by_cases h0 : (blk 0 (y 0)).1 < (c57_singWeight 0 n (x 0)).1
      · exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) (hvan 0 (y 0) (x 0) h0)
      · have h1 : (blk 1 (y 1)).1 < (c57_singWeight 1 n (x 1)).1 := by omega
        exact Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 4)) (hvan 1 (y 1) (x 1) h1)
    rw [hprod, zero_mul]

lemma c57_flag_contract_vanish_23 (n : ℕ)
    (B : (s : Fin 4) → Matrix (Fin (powDim4 c57_dSum n s)) (Fin (powDim4 c57_dSum n s)) ℂ)
    (blk : (s : Fin 4) → Fin (powDim4 c57_dSum n s) → Fin (n + 1))
    (hvan : ∀ (s : Fin 4) (y x : Fin (powDim4 c57_dSum n s)),
      (blk s y).1 < (c57_singWeight s n x).1 → B s y x = 0)
    (y : (s : Fin 4) → Fin (powDim4 c57_dSum n s))
    (hy : (blk 2 (y 2)).1 + (blk 3 (y 3)).1 < n) :
    ∑ x : (s : Fin 4) → Fin (powDim4 c57_dSum n s),
      (∏ s : Fin 4, B s (y s) (x s)) * tensorPow4 c57_D02_D13 n x = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : tensorPow4 c57_D02_D13 n x = 0
  · rw [hx, mul_zero]
  · have hsum := (c57_support_weight_sum n x hx).2
    have hprod : ∏ s : Fin 4, B s (y s) (x s) = 0 := by
      by_cases h2 : (blk 2 (y 2)).1 < (c57_singWeight 2 n (x 2)).1
      · exact Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 4)) (hvan 2 (y 2) (x 2) h2)
      · have h3 : (blk 3 (y 3)).1 < (c57_singWeight 3 n (x 3)).1 := by omega
        exact Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 4)) (hvan 3 (y 3) (x 3) h3)
    rw [hprod, zero_mul]

def c57_pair01Valid (a : Fin (c57_dSum 0)) (b : Fin (c57_dSum 1)) : Bool :=
  (decide (a.1 < 2) && decide (b.1 = 0)) || (decide (a.1 = 2) && decide (1 ≤ b.1))

def c57_pair12Valid (b : Fin (c57_dSum 1)) (c : Fin (c57_dSum 2)) : Bool :=
  (decide (b.1 = 0) && decide (c.1 < 2)) || (decide (1 ≤ b.1) && decide (c.1 = 2))

def c57_pair01ValidSet (n : ℕ) :
    Finset (Fin (powDim4 c57_dSum n 0) × Fin (powDim4 c57_dSum n 1)) :=
  Finset.univ.filter fun p =>
    ∀ j : Fin n, c57_pair01Valid
      (c41_powIdxEquiv c57_dSum n 0 p.1 j)
      (c41_powIdxEquiv c57_dSum n 1 p.2 j) = true

def c57_pair12ValidSet (n : ℕ) :
    Finset (Fin (powDim4 c57_dSum n 1) × Fin (powDim4 c57_dSum n 2)) :=
  Finset.univ.filter fun p =>
    ∀ j : Fin n, c57_pair12Valid
      (c41_powIdxEquiv c57_dSum n 1 p.1 j)
      (c41_powIdxEquiv c57_dSum n 2 p.2 j) = true

lemma c57_support_pair_valid (v : (s : Fin 4) → Fin (c57_dSum s)) (hv : c57_D02_D13 v ≠ 0) :
    c57_pair01Valid (v 0) (v 1) = true ∧ c57_pair12Valid (v 1) (v 2) = true := by
  simp only [c57_D02_D13, directSum] at hv
  split_ifs at hv with h₁ h₂
  · have h0 := h₁ 0; have h1 := h₁ 1; have h2 := h₁ 2
    simp only [dimD02, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    simp only [c57_pair01Valid, c57_pair12Valid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · left; omega
    · left; omega
  · have h0 := h₂ 0; have h1 := h₂ 1; have h2 := h₂ 2
    have hb0 := (v 0).2; have hb1 := (v 1).2; have hb2 := (v 2).2
    simp only [c57_dSum, dimD02, dimD13, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 hb0 hb1 hb2
    simp only [c57_pair01Valid, c57_pair12Valid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · right; omega
    · right; omega
  · exact False.elim (hv rfl)

lemma c57_support_pair_valid_pow (n : ℕ)
    (idx : (s : Fin 4) → Fin (powDim4 c57_dSum n s))
    (hidx : tensorPow4 c57_D02_D13 n idx ≠ 0) :
    (idx 0, idx 1) ∈ c57_pair01ValidSet n ∧ (idx 1, idx 2) ∈ c57_pair12ValidSet n := by
  rw [c41_tensorPow_apply] at hidx
  have hall : ∀ j : Fin n,
      c57_D02_D13 (fun s => c41_powIdxEquiv c57_dSum n s (idx s) j) ≠ 0 := by
    intro j hj
    exact hidx (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  constructor
  · simp only [c57_pair01ValidSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j => (c57_support_pair_valid _ (hall j)).1
  · simp only [c57_pair12ValidSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j => (c57_support_pair_valid _ (hall j)).2

lemma c57_card_pairValidPow {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (n : ℕ) (e₁ : γ ≃ (Fin n → α)) (e₂ : δ ≃ (Fin n → β))
    (P : α → β → Bool) :
    (Finset.univ.filter (fun p : γ × δ => ∀ j : Fin n, P (e₁ p.1 j) (e₂ p.2 j) = true)).card =
      (Fintype.card {q : α × β // P q.1 q.2 = true}) ^ n := by
  let S := {p : γ × δ // ∀ j : Fin n, P (e₁ p.1 j) (e₂ p.2 j) = true}
  let Q := {q : α × β // P q.1 q.2 = true}
  let eqv : S ≃ (Fin n → Q) :=
    { toFun := fun p j => ⟨(e₁ p.1.1 j, e₂ p.1.2 j), p.2 j⟩
      invFun := fun f =>
        ⟨(e₁.symm (fun j => (f j).1.1), e₂.symm (fun j => (f j).1.2)),
         fun j => by
           rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
           exact (f j).2⟩
      left_inv := fun p => by
        apply Subtype.ext
        exact Prod.ext (e₁.symm_apply_apply p.1.1) (e₂.symm_apply_apply p.1.2)
      right_inv := fun f => by
        funext j
        apply Subtype.ext
        exact Prod.ext (congrFun (e₁.apply_symm_apply _) j) (congrFun (e₂.apply_symm_apply _) j) }
  have hcard : (Finset.univ.filter (fun p : γ × δ =>
      ∀ j : Fin n, P (e₁ p.1 j) (e₂ p.2 j) = true)).card = Fintype.card S :=
    (Fintype.card_subtype _).symm
  rw [hcard, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_fin]

lemma c57_card_pair01ValidSet (n : ℕ) : (c57_pair01ValidSet n).card = 4 ^ n := by
  rw [c57_pair01ValidSet, c57_card_pairValidPow]
  have h4 : Fintype.card {q : Fin (c57_dSum 0) × Fin (c57_dSum 1) //
      c57_pair01Valid q.1 q.2 = true} = 4 := by decide
  rw [h4]

lemma c57_card_pair12ValidSet (n : ℕ) : (c57_pair12ValidSet n).card = 4 ^ n := by
  rw [c57_pair12ValidSet, c57_card_pairValidPow]
  have h4 : Fintype.card {q : Fin (c57_dSum 1) × Fin (c57_dSum 2) //
      c57_pair12Valid q.1 q.2 = true} = 4 := by decide
  rw [h4]

lemma c58_D02_D13_eq_directSum : c57_D02_D13 = directSum D02 D13 := rfl

lemma c58_kronecker_isUnit_det {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (Matrix.kroneckerMap (· * ·) A B).det := by
  rcases hA with ⟨uA, rfl⟩
  rcases hB with ⟨uB, rfl⟩
  rw [← Matrix.isUnit_iff_isUnit_det]
  have hone : Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  refine isUnit_iff_exists.mpr ⟨Matrix.kroneckerMap (· * ·) uA.inv uB.inv, ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, uA.val_inv, uB.val_inv, hone]
  · rw [← Matrix.mul_kronecker_mul, uA.inv_val, uB.inv_val, hone]

lemma c58_rdm_trace_re_eq_one {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (hT : T ≠ 0)
    (L : Finset (Fin 4)) :
    ((reducedDensityMatrix T L).trace).re = 1 := by
  have hH := reducedDensityMatrix_isHermitian T L
  have htr := hH.trace_eq_sum_eigenvalues
  have hre : ((reducedDensityMatrix T L).trace).re = ∑ i, hH.eigenvalues i := by
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact Complex.ofReal_re (hH.eigenvalues i)
  rw [hre]
  exact c3_reducedDensityMatrix_eigenvalues_sum T hT L

lemma c58_shannon_le_log2_of_support {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) (S : Finset α) (M : ℕ) (_hM : 1 ≤ M) (hcard : S.card ≤ M)
    (hd0 : ∀ a, 0 ≤ d a) (hd1 : ∑ a : α, d a = 1) (hsupp : ∀ a, a ∉ S → d a = 0) :
    (-∑ a : α, d a * Real.log (d a) / Real.log 2) ≤ Real.log (M : ℝ) / Real.log 2 := by
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∑ a : α, d a = 0 := Finset.sum_eq_zero (fun a _ => hsupp a (by simp [h]))
    linarith
  have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr hS_ne
  let e := S.equivFin
  let p : Fin S.card → ℝ := fun j => d (e.symm j).1
  have hp0 : ∀ j, 0 ≤ p j := fun j => hd0 _
  have hsum_S : ∑ a ∈ S, d a = 1 := by
    rw [← hd1]
    exact Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => hsupp a ha)
  have hp1 : ∑ j : Fin S.card, p j = 1 := by
    have h1 : ∑ j : Fin S.card, d (e.symm j).1 = ∑ x : S, d x.1 :=
      Equiv.sum_comp e.symm (fun x : S => d x.1)
    have h2 : ∑ x : S, d x.1 = ∑ a ∈ S, d a := by
      rw [← Finset.sum_attach S (fun a => d a)]
      rfl
    exact h1.trans (h2.trans hsum_S)
  have hent_eq : ∑ a : α, d a * Real.log (d a) / Real.log 2 =
      ∑ j : Fin S.card, p j * Real.log (p j) / Real.log 2 := by
    have h0 : ∑ a ∈ S, d a * Real.log (d a) / Real.log 2 =
        ∑ a : α, d a * Real.log (d a) / Real.log 2 := by
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro a _ ha
      rw [hsupp a ha]
      simp only [zero_mul, zero_div]
    have h1 : ∑ j : Fin S.card, d (e.symm j).1 * Real.log (d (e.symm j).1) / Real.log 2 =
        ∑ x : S, d x.1 * Real.log (d x.1) / Real.log 2 :=
      Equiv.sum_comp e.symm (fun x : S => d x.1 * Real.log (d x.1) / Real.log 2)
    have h2 : ∑ x : S, d x.1 * Real.log (d x.1) / Real.log 2 =
        ∑ a ∈ S, d a * Real.log (d a) / Real.log 2 := by
      rw [← Finset.sum_attach S (fun a => d a * Real.log (d a) / Real.log 2)]
      rfl
    exact h0.symm.trans (h2.symm.trans h1.symm)
  rw [hent_eq]
  have h1 := c55_shannon_le_log2_card hS_pos p hp0 hp1
  have h2 : Real.log (S.card : ℝ) / Real.log 2 ≤ Real.log (M : ℝ) / Real.log 2 := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (Real.log_pos (by norm_num)))
    exact Real.log_le_log (Nat.cast_pos.mpr hS_pos) (Nat.cast_le.mpr hcard)
  linarith

lemma c58_bell_unnormRDM_eq_one {dim : Fin 4 → ℕ} (i j : Fin 4) (_hij : i ≠ j)
    (hi : dim i = 2) (hj : dim j = 2) (hother : ∀ s, s ≠ i → s ≠ j → dim s = 1)
    (T : Tensor 4 dim) (hT : ∀ x, T x = if (x i).1 = (x j).1 then 1 else 0)
    (L : Finset (Fin 4)) (hiL : i ∈ L) (hjL : j ∉ L) :
    c14_unnormRDM T L = 1 := by
  ext a b
  dsimp [c14_unnormRDM]
  simp_rw [hT]
  have h1 : ∀ s : Fin 4, s ≠ i → s ≠ j → ∀ u v : Fin (dim s), u = v := by
    intro s hsi hsj u v
    have hd := hother s hsi hsj
    exact Fin.ext (by omega)
  let r0 : (s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1) := fun s =>
    if hs : s.1 = j then ⟨(a ⟨i, hiL⟩).1, by rw [hs, hj, ← hi]; exact (a ⟨i, hiL⟩).2⟩
    else ⟨0, by have := hother s.1 (fun h => s.2 (h ▸ hiL)) hs; omega⟩
  rw [Finset.sum_eq_single r0]
  · have hai : combineIdx L a r0 i = a ⟨i, hiL⟩ := by simp only [combineIdx, hiL, ↓reduceDIte]
    have haj : combineIdx L a r0 j = r0 ⟨j, hjL⟩ := by simp only [combineIdx, hjL, ↓reduceDIte]
    have hbi : combineIdx L b r0 i = b ⟨i, hiL⟩ := by simp only [combineIdx, hiL, ↓reduceDIte]
    have hbj : combineIdx L b r0 j = r0 ⟨j, hjL⟩ := by simp only [combineIdx, hjL, ↓reduceDIte]
    have hr0 : (r0 ⟨j, hjL⟩).1 = (a ⟨i, hiL⟩).1 := by simp only [r0, ↓reduceDIte]
    rw [hai, haj, hbi, hbj, hr0]
    simp only [↓reduceIte, one_mul]
    by_cases hab : a = b
    · subst hab; simp only [Matrix.one_apply, ↓reduceIte, map_one]
    · have hne : (b ⟨i, hiL⟩).1 ≠ (a ⟨i, hiL⟩).1 := by
        intro heq; apply hab; funext ⟨s, hs⟩
        by_cases hsi : s = i
        · subst hsi; exact Fin.ext heq.symm
        · exact h1 s hsi (fun hsj => hjL (hsj ▸ hs)) _ _
      simp only [Matrix.one_apply, hab, hne, ↓reduceIte, map_zero]
  · intro r _ hne
    have hnej : (r ⟨j, hjL⟩).1 ≠ (a ⟨i, hiL⟩).1 := by
      intro heq; apply hne; funext ⟨s, hs⟩
      by_cases hsj : s = j
      · subst hsj; exact Fin.ext (by simp only [r0, ↓reduceDIte, heq])
      · exact h1 s (fun hsi => hs (hsi ▸ hiL)) hsj _ _
    have hai : combineIdx L a r i = a ⟨i, hiL⟩ := by simp only [combineIdx, hiL, ↓reduceDIte]
    have haj : combineIdx L a r j = r ⟨j, hjL⟩ := by simp only [combineIdx, hjL, ↓reduceDIte]
    rw [hai, haj]
    simp only [Ne.symm hnej, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ r0) h

lemma c58_D02_price_ge : Real.sqrt 2 ≤ qte_regSquareCroftonPrice D02 := by
  have hge := c24_squareCroftonEntropy_le_qte_reg D02 c57_D02_ne_zero
  have hcut : ∀ (L : Finset (Fin 4)),
      ((0 : Fin 4) ∈ L ∧ (2 : Fin 4) ∉ L ∨ (2 : Fin 4) ∈ L ∧ (0 : Fin 4) ∉ L) →
      Fintype.card ((s : L) → Fin (dimD02 s.1)) = 2 →
      cutEntropy D02 L = 1 := by
    intro L hL hcard
    have hid : c14_unnormRDM D02 L = 1 := by
      rcases hL with ⟨h0, h2⟩ | ⟨h2, h0⟩
      · exact c58_bell_unnormRDM_eq_one 0 2 (by decide) rfl rfl
          (fun s hs0 hs2 => by fin_cases s <;> simp_all [dimD02])
          D02 (fun _ => rfl) L h0 h2
      · exact c58_bell_unnormRDM_eq_one 2 0 (by decide) rfl rfl
          (fun s hs2 hs0 => by fin_cases s <;> simp_all [dimD02])
          D02 (fun x => by dsimp [D02]; simp only [eq_comm]) L h2 h0
    have htr : ((c14_unnormRDM D02 L).trace).re = (2 : ℝ) := by
      rw [hid, Matrix.trace_one]; simp [hcard]
    have h := c33_cutEntropy_of_unnormRDM_idem D02 L (r := 2) (by norm_num)
      (by rw [hid, mul_one]) htr
    rw [h]; push_cast; exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
  have h0 : cutEntropy D02 {0} = 1 := hcut {0} (Or.inl ⟨by decide, by decide⟩) (by decide)
  have h2 : cutEntropy D02 {2} = 1 := hcut {2} (Or.inr ⟨by decide, by decide⟩) (by decide)
  have h01 : cutEntropy D02 {0, 1} = 1 := hcut {0, 1} (Or.inl ⟨by decide, by decide⟩) (by decide)
  have h12 : cutEntropy D02 {1, 2} = 1 := hcut {1, 2} (Or.inr ⟨by decide, by decide⟩) (by decide)
  have h1 : 0 ≤ cutEntropy D02 {1} := c3_cutEntropy_nonneg D02 {1}
  have h3 : 0 ≤ cutEntropy D02 {3} := c3_cutEntropy_nonneg D02 {3}
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hsq : Real.sqrt 2 ≤ squareCroftonEntropy D02 := by
    change Real.sqrt 2 ≤
      (1 - Real.sqrt 2 / 2) * (cutEntropy D02 {0} + cutEntropy D02 {1} +
        cutEntropy D02 {2} + cutEntropy D02 {3}) +
      (Real.sqrt 2 - 1) * (cutEntropy D02 {0, 1} + cutEntropy D02 {1, 2})
    rw [h0, h2, h01, h12]; nlinarith
  linarith

lemma c58_D13_price_ge : Real.sqrt 2 ≤ qte_regSquareCroftonPrice D13 := by
  have hge := c24_squareCroftonEntropy_le_qte_reg D13 c57_D13_ne_zero
  have hcut : ∀ (L : Finset (Fin 4)),
      ((1 : Fin 4) ∈ L ∧ (3 : Fin 4) ∉ L ∨ (3 : Fin 4) ∈ L ∧ (1 : Fin 4) ∉ L) →
      Fintype.card ((s : L) → Fin (dimD13 s.1)) = 2 →
      cutEntropy D13 L = 1 := by
    intro L hL hcard
    have hid : c14_unnormRDM D13 L = 1 := by
      rcases hL with ⟨h1, h3⟩ | ⟨h3, h1⟩
      · exact c58_bell_unnormRDM_eq_one 1 3 (by decide) rfl rfl
          (fun s hs1 hs3 => by fin_cases s <;> simp_all [dimD13])
          D13 (fun _ => rfl) L h1 h3
      · exact c58_bell_unnormRDM_eq_one 3 1 (by decide) rfl rfl
          (fun s hs3 hs1 => by fin_cases s <;> simp_all [dimD13])
          D13 (fun x => by dsimp [D13]; simp only [eq_comm]) L h3 h1
    have htr : ((c14_unnormRDM D13 L).trace).re = (2 : ℝ) := by
      rw [hid, Matrix.trace_one]; simp [hcard]
    have h := c33_cutEntropy_of_unnormRDM_idem D13 L (r := 2) (by norm_num)
      (by rw [hid, mul_one]) htr
    rw [h]; push_cast; exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
  have h1 : cutEntropy D13 {1} = 1 := hcut {1} (Or.inl ⟨by decide, by decide⟩) (by decide)
  have h3 : cutEntropy D13 {3} = 1 := hcut {3} (Or.inr ⟨by decide, by decide⟩) (by decide)
  have h01 : cutEntropy D13 {0, 1} = 1 := hcut {0, 1} (Or.inl ⟨by decide, by decide⟩) (by decide)
  have h12 : cutEntropy D13 {1, 2} = 1 := hcut {1, 2} (Or.inl ⟨by decide, by decide⟩) (by decide)
  have h0 : 0 ≤ cutEntropy D13 {0} := c3_cutEntropy_nonneg D13 {0}
  have h2 : 0 ≤ cutEntropy D13 {2} := c3_cutEntropy_nonneg D13 {2}
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hsq : Real.sqrt 2 ≤ squareCroftonEntropy D13 := by
    change Real.sqrt 2 ≤
      (1 - Real.sqrt 2 / 2) * (cutEntropy D13 {0} + cutEntropy D13 {1} +
        cutEntropy D13 {2} + cutEntropy D13 {3}) +
      (Real.sqrt 2 - 1) * (cutEntropy D13 {0, 1} + cutEntropy D13 {1, 2})
    rw [h1, h3, h01, h12]; nlinarith
  linarith

lemma c58_regSquareCroftonPrice_D02_D13_le_of_bounds
    (hsing : ∀ (n : ℕ), 1 ≤ n →
      ∀ (A : (s : Fin 4) → Matrix (Fin (powDim4 c57_dSum n s)) (Fin (powDim4 c57_dSum n s)) ℂ),
        localInvertible A →
        cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {0} +
        cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {1} +
        cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {2} +
        cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {3} ≤
          4 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) + 6 * (n : ℝ))
    (hpair : ∀ (n : ℕ), 1 ≤ n →
      ∀ (A : (s : Fin 4) → Matrix (Fin (powDim4 c57_dSum n s)) (Fin (powDim4 c57_dSum n s)) ℂ),
        localInvertible A →
        cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {0, 1} ≤ 2 * (n : ℝ) ∧
        cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {1, 2} ≤ 2 * (n : ℝ)) :
    qte_regSquareCroftonPrice c57_D02_D13 ≤ 2 + Real.sqrt 2 := by
  refine c56_regSquareCroftonPrice_le_two_add_sqrt_two c57_D02_D13 c57_D02_D13_ne_zero ?_
  intro n hn
  change sSup { v : ℝ | ∃ (A : (s : Fin 4) → Matrix (Fin (powDim4 c57_dSum n s)) (Fin (powDim4 c57_dSum n s)) ℂ),
      localInvertible A ∧ v = squareCroftonEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) } ≤ _
  refine csSup_le ?_ ?_
  · refine ⟨squareCroftonEntropy (localFilterAct (fun _ => 1) (tensorPow4 c57_D02_D13 n)),
      fun _ => 1, fun _ => isUnit_one, rfl⟩
  · rintro v ⟨A, hA, rfl⟩
    exact c56_D02_D13_crofton_bound_of_flag_sum n _ _ _ (hsing n hn A hA)
      (hpair n hn A hA).1 (hpair n hn A hA).2

lemma c58_regZeta_D02_directSum_D13_of_price_bounds
    (h_le : qte_regSquareCroftonPrice c57_D02_D13 ≤ 2 + Real.sqrt 2)
    (h02 : Real.sqrt 2 ≤ qte_regSquareCroftonPrice D02)
    (h13 : Real.sqrt 2 ≤ qte_regSquareCroftonPrice D13) :
    c55_regZeta c57_D02_D13 = c55_regZeta D02 + c55_regZeta D13 := by
  have hge : c55_regZeta D02 + c55_regZeta D13 ≤ c55_regZeta c57_D02_D13 :=
    c55_regZeta_directSum_superadd D02 D13 c57_D02_ne_zero c57_D13_ne_zero
  have hz_le : c55_regZeta c57_D02_D13 ≤ (2 : ℝ) ^ ((2 + Real.sqrt 2) / 2) := by
    change (2 : ℝ) ^ (qte_regSquareCroftonPrice c57_D02_D13 / 2) ≤ (2 : ℝ) ^ ((2 + Real.sqrt 2) / 2)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hz02 : (2 : ℝ) ^ (Real.sqrt 2 / 2) ≤ c55_regZeta D02 := by
    change (2 : ℝ) ^ (Real.sqrt 2 / 2) ≤ (2 : ℝ) ^ (qte_regSquareCroftonPrice D02 / 2)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hz13 : (2 : ℝ) ^ (Real.sqrt 2 / 2) ≤ c55_regZeta D13 := by
    change (2 : ℝ) ^ (Real.sqrt 2 / 2) ≤ (2 : ℝ) ^ (qte_regSquareCroftonPrice D13 / 2)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow : (2 : ℝ) ^ ((2 + Real.sqrt 2) / 2) = (2 : ℝ) ^ (Real.sqrt 2 / 2) + (2 : ℝ) ^ (Real.sqrt 2 / 2) := by
    have hsplit : (2 + Real.sqrt 2) / 2 = 1 + Real.sqrt 2 / 2 := by ring
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  linarith

lemma c58_log2_four_pow (n : ℕ) :
    Real.log ((4 ^ n : ℕ) : ℝ) / Real.log 2 = 2 * (n : ℝ) := by
  have h4 : ((4 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (2 * n) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [h4, Real.log_pow, mul_div_cancel_right₀ _ hlog2]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

lemma c58_shannon_le_two_mul_of_support_four_pow {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) (S : Finset α) (n : ℕ) (hcard : S.card ≤ 4 ^ n)
    (hd0 : ∀ a, 0 ≤ d a) (hd1 : ∑ a : α, d a = 1) (hsupp : ∀ a, a ∉ S → d a = 0) :
    (-∑ a : α, d a * Real.log (d a) / Real.log 2) ≤ 2 * (n : ℝ) := by
  have hle := c58_shannon_le_log2_of_support d S (4 ^ n) (Nat.one_le_pow n 4 (Nat.zero_lt_succ 3))
    hcard hd0 hd1 hsupp
  rw [c58_log2_four_pow n] at hle
  exact hle

lemma c58_regSquareCroftonPrice_D02_D13_ge :
    2 + Real.sqrt 2 ≤ qte_regSquareCroftonPrice c57_D02_D13 := by
  have hge : c55_regZeta D02 + c55_regZeta D13 ≤ c55_regZeta c57_D02_D13 :=
    c55_regZeta_directSum_superadd D02 D13 c57_D02_ne_zero c57_D13_ne_zero
  have hz02 : (2 : ℝ) ^ (Real.sqrt 2 / 2) ≤ c55_regZeta D02 := by
    change (2 : ℝ) ^ (Real.sqrt 2 / 2) ≤ (2 : ℝ) ^ (qte_regSquareCroftonPrice D02 / 2)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [c58_D02_price_ge])
  have hz13 : (2 : ℝ) ^ (Real.sqrt 2 / 2) ≤ c55_regZeta D13 := by
    change (2 : ℝ) ^ (Real.sqrt 2 / 2) ≤ (2 : ℝ) ^ (qte_regSquareCroftonPrice D13 / 2)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [c58_D13_price_ge])
  have hpow : (2 : ℝ) ^ ((2 + Real.sqrt 2) / 2) =
      (2 : ℝ) ^ (Real.sqrt 2 / 2) + (2 : ℝ) ^ (Real.sqrt 2 / 2) := by
    rw [show (2 + Real.sqrt 2) / 2 = 1 + Real.sqrt 2 / 2 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
  have hle : (2 : ℝ) ^ ((2 + Real.sqrt 2) / 2) ≤
      (2 : ℝ) ^ (qte_regSquareCroftonPrice c57_D02_D13 / 2) := by
    change (2 : ℝ) ^ ((2 + Real.sqrt 2) / 2) ≤ c55_regZeta c57_D02_D13; linarith
  by_contra hlt
  push Not at hlt
  have hstrict : (2 : ℝ) ^ (qte_regSquareCroftonPrice c57_D02_D13 / 2) <
      (2 : ℝ) ^ ((2 + Real.sqrt 2) / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  linarith

lemma c58_subspace_unitary_mul_vanish {α β : Type*} [Fintype α]
    (V K : Matrix α α ℂ) (M : Matrix α β ℂ) (S T : Finset α)
    (hM : ∀ p b, p ∉ S → M p b = 0)
    (hVK : ∀ a p, a ∉ T → p ∈ S → (V.conjTranspose * K) a p = 0) :
    ∀ a b, a ∉ T → (V.conjTranspose * (K * M)) a b = 0 := by
  intro a b ha
  rw [← Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun p _ => ?_)
  by_cases hp : p ∈ S
  · rw [hVK a p ha hp, zero_mul]
  · rw [hM p b hp, mul_zero]

lemma c58_conj_gram_diag_zero {α β : Type*} [Fintype α] [Fintype β]
    (V : Matrix α α ℂ) (X : Matrix α β ℂ) (c : ℂ) (a : α)
    (hVX : ∀ b : β, (V.conjTranspose * X) a b = 0) :
    (V.conjTranspose * (c • (X * X.conjTranspose)) * V) a a = 0 := by
  have h1 : V.conjTranspose * (c • (X * X.conjTranspose)) * V =
      c • ((V.conjTranspose * X) * (V.conjTranspose * X).conjTranspose) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h1, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have h0 : ∑ b : β, (V.conjTranspose * X) a b * (V.conjTranspose * X).conjTranspose b a = 0 :=
    Finset.sum_eq_zero (fun b _ => by rw [hVX b, zero_mul])
  rw [h0, mul_zero]

lemma c58_conj_gram_diag_re_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (V : Matrix α α ℂ) (X : Matrix α β ℂ) (c : ℝ) (hc : 0 ≤ c) (a : α) :
    0 ≤ ((V.conjTranspose * ((c : ℂ) • (X * X.conjTranspose)) * V) a a).re := by
  have h1 : V.conjTranspose * ((c : ℂ) • (X * X.conjTranspose)) * V =
      (c : ℂ) • ((V.conjTranspose * X) * (V.conjTranspose * X).conjTranspose) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h1, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg hc ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg (fun b _ => ?_)
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

lemma c58_conj_sum_diag_re_eq {α : Type*} [Fintype α] [DecidableEq α]
    (H V : Matrix α α ℂ) (hV : V * V.conjTranspose = 1) :
    ∑ a : α, ((V.conjTranspose * H * V) a a).re = (H.trace).re := by
  have htr : (V.conjTranspose * H * V).trace = H.trace := by
    rw [Matrix.trace_mul_comm (V.conjTranspose * H) V, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [← htr]
  change ∑ a : α, ((V.conjTranspose * H * V) a a).re =
    (∑ a : α, (V.conjTranspose * H * V) a a).re
  rw [Complex.re_sum]

lemma c58_regZeta_D02_directSum_D13_of_bounds
    (hsing : ∀ (n : ℕ), 1 ≤ n →
      ∀ (A : (s : Fin 4) → Matrix (Fin (powDim4 c57_dSum n s)) (Fin (powDim4 c57_dSum n s)) ℂ),
        localInvertible A →
        cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {0} +
        cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {1} +
        cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {2} +
        cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {3} ≤
          4 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) + 6 * (n : ℝ))
    (hpair : ∀ (n : ℕ), 1 ≤ n →
      ∀ (A : (s : Fin 4) → Matrix (Fin (powDim4 c57_dSum n s)) (Fin (powDim4 c57_dSum n s)) ℂ),
        localInvertible A →
        cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {0, 1} ≤ 2 * (n : ℝ) ∧
        cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {1, 2} ≤ 2 * (n : ℝ)) :
    qte_regSquareCroftonPrice c57_D02_D13 = 2 + Real.sqrt 2 ∧
    c55_regZeta c57_D02_D13 = c55_regZeta D02 + c55_regZeta D13 := by
  have hle := c58_regSquareCroftonPrice_D02_D13_le_of_bounds hsing hpair
  exact ⟨le_antisymm hle c58_regSquareCroftonPrice_D02_D13_ge,
    c58_regZeta_D02_directSum_D13_of_price_bounds hle c58_D02_price_ge c58_D13_price_ge⟩

lemma c58_conj_gram_diag_shannon_le_two_mul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (V K : Matrix α α ℂ) (M : Matrix α β ℂ) (c : ℝ) (hc : 0 ≤ c)
    (S T : Finset α) (n : ℕ)
    (hV : V * V.conjTranspose = 1)
    (hcard : T.card ≤ 4 ^ n)
    (htr : (((c : ℂ) • ((K * M) * (K * M).conjTranspose)).trace).re = 1)
    (hM : ∀ p b, p ∉ S → M p b = 0)
    (hVK : ∀ a p, a ∉ T → p ∈ S → (V.conjTranspose * K) a p = 0) :
    (-∑ a : α, ((V.conjTranspose * ((c : ℂ) • ((K * M) * (K * M).conjTranspose)) * V) a a).re *
      Real.log (((V.conjTranspose * ((c : ℂ) • ((K * M) * (K * M).conjTranspose)) * V) a a).re) /
      Real.log 2) ≤ 2 * (n : ℝ) := by
  let X : Matrix α β ℂ := K * M
  let H : Matrix α α ℂ := (c : ℂ) • (X * X.conjTranspose)
  let d : α → ℝ := fun a => ((V.conjTranspose * H * V) a a).re
  refine c58_shannon_le_two_mul_of_support_four_pow d T n hcard ?_ ?_ ?_
  · intro a
    exact c58_conj_gram_diag_re_nonneg V X c hc a
  · exact (c58_conj_sum_diag_re_eq H V hV).trans htr
  · intro a ha
    have h0 := c58_conj_gram_diag_zero V X (c : ℂ) a
      (fun b => c58_subspace_unitary_mul_vanish V K M S T hM hVK a b ha)
    change ((V.conjTranspose * H * V) a a).re = 0
    rw [h0, Complex.zero_re]

lemma c58_localInvertible_conjTranspose_mul {dim : Fin 4 → ℕ}
    (U A : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hU₁ : ∀ s, (U s).conjTranspose * U s = 1)
    (hU₂ : ∀ s, U s * (U s).conjTranspose = 1)
    (hA : localInvertible A) :
    localInvertible (fun s => (U s).conjTranspose * A s) := by
  intro s
  have hUs : IsUnit (U s).conjTranspose :=
    isUnit_iff_exists.mpr ⟨U s, hU₁ s, hU₂ s⟩
  exact hUs.mul (hA s)

lemma c59_tensorNormSq_eq_sum_normSq {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    tensorNormSq T = ∑ x : (s : Fin 4) → Fin (dim s), Complex.normSq (T x) := by
  simp only [tensorNormSq, Complex.normSq_eq_norm_sq]

lemma c59_rdm_apply {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (L : Finset (Fin 4))
    (a₁ a₂ : (s : L) → Fin (dim s.1)) :
    reducedDensityMatrix T L a₁ a₂ =
      (((tensorNormSq T)⁻¹ : ℝ) : ℂ) *
        ∑ b : (s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1),
          T (combineIdx L a₁ b) * star (T (combineIdx L a₂ b)) := by
  have hn0 : 0 ≤ tensorNormSq T := by
    rw [c59_tensorNormSq_eq_sum_normSq]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  dsimp only [reducedDensityMatrix]
  by_cases h0 : tensorNormSq T = 0
  · have hT0 : T = 0 := by
      funext x
      have hsum : ∑ y, Complex.normSq (T y) = 0 := by rwa [← c59_tensorNormSq_eq_sum_normSq]
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hsum x
          (Finset.mem_univ x))
    subst hT0
    simp [normalizeTensor, tensorNormSq]
  · have hsqrt_ne_r : Real.sqrt (tensorNormSq T) ≠ 0 :=
      fun h => h0 ((Real.sqrt_eq_zero hn0).mp h)
    have hsqrt_ne : (Real.sqrt (tensorNormSq T) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsqrt_ne_r
    have hn_ne : (tensorNormSq T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    have hsqrt_sq : (Real.sqrt (tensorNormSq T) : ℂ) * (Real.sqrt (tensorNormSq T) : ℂ) =
        (tensorNormSq T : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn0]
    have hnorm_eq : ∀ x, normalizeTensor T x = T x / (Real.sqrt (tensorNormSq T) : ℂ) :=
      fun _ => rfl
    have hstar : star (Real.sqrt (tensorNormSq T) : ℂ) = (Real.sqrt (tensorNormSq T) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hnorm_eq, hnorm_eq, star_div₀, hstar, Complex.ofReal_inv]
    field_simp [hsqrt_ne, hn_ne]
    rw [← hsqrt_sq]
    ring

lemma c59_rdm_diag_re_eq {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (L : Finset (Fin 4))
    (a : (s : L) → Fin (dim s.1)) :
    (reducedDensityMatrix T L a a).re =
      (tensorNormSq T)⁻¹ *
        ∑ b : (s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1),
          Complex.normSq (T (combineIdx L a b)) := by
  rw [c59_rdm_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hmul : T (combineIdx L a b) * star (T (combineIdx L a b)) =
      (Complex.normSq (T (combineIdx L a b)) : ℂ) := Complex.mul_conj _
  rw [hmul, Complex.ofReal_re]

def c59_splitEquiv {dim : Fin 4 → ℕ} (L : Finset (Fin 4)) :
    (((s : L) → Fin (dim s.1)) × ((s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1))) ≃
      ((s : Fin 4) → Fin (dim s)) where
  toFun p := combineIdx L p.1 p.2
  invFun x := (fun s => x s.1, fun s => x s.1)
  left_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
    · dsimp only [combineIdx]; rw [dite_eq_left s.2]
    · dsimp only [combineIdx]; rw [dite_eq_right s.2]
  right_inv x := by
    funext s
    by_cases hs : s ∈ L
    · dsimp only [combineIdx]; rw [dite_eq_left hs]
    · dsimp only [combineIdx]; rw [dite_eq_right hs]

lemma c59_prod_split (L : Finset (Fin 4)) (f : Fin 4 → ℂ) :
    (∏ s : Fin 4, f s) =
      (∏ s : L, f s.1) * (∏ s : {s : Fin 4 // s ∉ L}, f s.1) := by
  rw [← Finset.prod_mul_prod_compl L f, Finset.prod_coe_sort L f]
  congr 1
  rw [← Finset.prod_coe_sort Lᶜ f]
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ => Finset.mem_compl) _ _ (fun _ => rfl)

def c59_pairEquiv {dim : Fin 4 → ℕ} {i j : Fin 4} (hij : i ≠ j) :
    ((s : ({i, j} : Finset (Fin 4))) → Fin (dim s.1)) ≃ Fin (dim i) × Fin (dim j) where
  toFun a := (a ⟨i, Finset.mem_insert_self i {j}⟩,
    a ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
  invFun p s :=
    if h : s.1 = i then Fin.cast (congrArg dim h.symm) p.1
    else Fin.cast (congrArg dim (by
      have hs := s.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      exact (hs.resolve_left h).symm)) p.2
  left_inv a := by
    funext s
    rcases s with ⟨s, hs⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · simp only [↓reduceDIte, Fin.cast_refl, id_eq]
    · simp only [hij.symm, ↓reduceDIte, Fin.cast_refl, id_eq]
  right_inv p := Prod.ext
    (by simp only [↓reduceDIte, Fin.cast_refl, id_eq])
    (by simp only [hij.symm, ↓reduceDIte, Fin.cast_refl, id_eq])

lemma c59_submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M N : Matrix β β ℂ) :
    M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma c59_submatrix_one_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix e e = (1 : Matrix α α ℂ) := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]

lemma c59_localFilterAct_one {dim : Fin 4 → ℕ} (T : Tensor 4 dim) :
    localFilterAct (fun s => (1 : Matrix (Fin (dim s)) (Fin (dim s)) ℂ)) T = T := by
  funext y
  dsimp only [localFilterAct]
  rw [Finset.sum_eq_single y]
  · simp only [Matrix.one_apply_eq, Finset.prod_const_one, one_mul]
  · intro x _ hxy
    have hne : ∃ s : Fin 4, y s ≠ x s := by
      by_contra hall
      push Not at hall
      exact hxy (funext fun s => (hall s).symm)
    rcases hne with ⟨s, hs⟩
    have hprod : (∏ t : Fin 4, (1 : Matrix (Fin (dim t)) (Fin (dim t)) ℂ) (y t) (x t)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (Matrix.one_apply_ne hs)
    rw [hprod, zero_mul]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

lemma c59_pair_cut_le {dim : Fin 4 → ℕ} {i j : Fin 4} (hij : i ≠ j)
    (T : Tensor 4 dim) (A : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hA : localInvertible A) (S₀ : Finset (Fin (dim i) × Fin (dim j))) (n : ℕ)
    (hScard : S₀.card ≤ 4 ^ n)
    (hsupp : ∀ x : (s : Fin 4) → Fin (dim s), T x ≠ 0 → (x i, x j) ∈ S₀) :
    cutEntropy (localFilterAct A T) {i, j} ≤ 2 * (n : ℝ) := by
  let L : Finset (Fin 4) := {i, j}
  let Y := localFilterAct A T
  by_cases hY : Y = 0
  · change cutEntropy Y L ≤ 2 * (n : ℝ)
    rw [hY, c50_cutEntropy_zero]
    positivity
  let e := c59_pairEquiv (dim := dim) hij
  let K₀ := Matrix.kroneckerMap (· * ·) (A i) (A j)
  have hK₀ : IsUnit K₀.det := c58_kronecker_isUnit_det (A i) (A j) (hA i) (hA j)
  rcases c57_subspace_unitary_exists K₀ hK₀ S₀ with ⟨V₀, T₀, hV₀1, hV₀2, hT₀card, hV₀K₀⟩
  let K := K₀.submatrix e e
  let V := V₀.submatrix e e
  let S : Finset ((s : L) → Fin (dim s.1)) := S₀.map e.symm.toEmbedding
  let Tset : Finset ((s : L) → Fin (dim s.1)) := T₀.map e.symm.toEmbedding
  have hV1 : V.conjTranspose * V = 1 := by
    rw [Matrix.conjTranspose_submatrix, c59_submatrix_mul_equiv, hV₀1, c59_submatrix_one_equiv]
  have hV2 : V * V.conjTranspose = 1 := by
    rw [Matrix.conjTranspose_submatrix, c59_submatrix_mul_equiv, hV₀2, c59_submatrix_one_equiv]
  have hTcard : Tset.card ≤ 4 ^ n := by
    rw [Finset.card_map]
    exact le_trans hT₀card hScard
  have hVK : ∀ a p, a ∉ Tset → p ∈ S → (V.conjTranspose * K) a p = 0 := by
    intro a p ha hp
    have ha' : e a ∉ T₀ := fun h => ha (Finset.mem_map.mpr ⟨e a, h, e.symm_apply_apply a⟩)
    have hp' : e p ∈ S₀ := by
      rcases Finset.mem_map.mp hp with ⟨q, hq, hqp⟩
      rw [← hqp]
      change e (e.symm q) ∈ S₀
      rw [e.apply_symm_apply]
      exact hq
    rw [Matrix.conjTranspose_submatrix, c59_submatrix_mul_equiv, Matrix.submatrix_apply]
    exact hV₀K₀ (e a) ha' (e p) hp'
  let M : Matrix ((s : L) → Fin (dim s.1)) ((s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1)) ℂ :=
    fun p b =>
      ∑ q : (s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1),
        (∏ s : {s : Fin 4 // s ∉ L}, A s.1 (b s) (q s)) * T (combineIdx L p q)
  have hM : ∀ p b, p ∉ S → M p b = 0 := by
    intro p b hp
    have hp' : e p ∉ S₀ := fun h => hp (Finset.mem_map.mpr ⟨e p, h, e.symm_apply_apply p⟩)
    refine Finset.sum_eq_zero fun q _ => ?_
    have hT0 : T (combineIdx L p q) = 0 := by
      by_contra hne
      have hmem := hsupp (combineIdx L p q) hne
      have hpi : combineIdx L p q i = p ⟨i, Finset.mem_insert_self i {j}⟩ := by
        dsimp only [combineIdx]; rw [dite_eq_left (Finset.mem_insert_self i {j})]
      have hpj : combineIdx L p q j =
          p ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ := by
        dsimp only [combineIdx]
        rw [dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))]
      rw [hpi, hpj] at hmem
      exact hp' hmem
    rw [hT0, mul_zero]
  have hKM : ∀ a b, (K * M) a b = Y (combineIdx L a b) := by
    intro a b
    dsimp only [Y, localFilterAct]
    have hsplit :
        (∑ x : (s : Fin 4) → Fin (dim s),
            (∏ s : Fin 4, A s (combineIdx L a b s) (x s)) * T x) =
          ∑ pq : ((s : L) → Fin (dim s.1)) × ((s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1)),
            (∏ s : Fin 4, A s (combineIdx L a b s) (combineIdx L pq.1 pq.2 s)) *
              T (combineIdx L pq.1 pq.2) :=
      (Fintype.sum_equiv (c59_splitEquiv L) _ _ (fun _ => rfl)).symm
    rw [hsplit, Fintype.sum_prod_type, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [M]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [c59_prod_split L]
    have hLprod :
        (∏ s : L, A s.1 (combineIdx L a b s.1) (combineIdx L p q s.1)) = K a p := by
      let f : Fin 4 → ℂ := fun t => A t (combineIdx L a b t) (combineIdx L p q t)
      have hprod_f : (∏ s : L, f s.1) = f i * f j := by
        rw [Finset.prod_coe_sort L f]
        exact Finset.prod_pair hij
      change (∏ s : L, f s.1) = K a p
      rw [hprod_f]
      dsimp only [f]
      have hai : combineIdx L a b i = a ⟨i, Finset.mem_insert_self i {j}⟩ := by
        dsimp only [combineIdx]; rw [dite_eq_left (Finset.mem_insert_self i {j})]
      have haj : combineIdx L a b j =
          a ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ := by
        dsimp only [combineIdx]
        rw [dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))]
      have hpi : combineIdx L p q i = p ⟨i, Finset.mem_insert_self i {j}⟩ := by
        dsimp only [combineIdx]; rw [dite_eq_left (Finset.mem_insert_self i {j})]
      have hpj : combineIdx L p q j =
          p ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ := by
        dsimp only [combineIdx]
        rw [dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))]
      rw [hai, haj, hpi, hpj]
      simp only [K, K₀, e, c59_pairEquiv, Equiv.coe_fn_mk, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply]
    have hCprod :
        (∏ s : {s : Fin 4 // s ∉ L}, A s.1 (combineIdx L a b s.1) (combineIdx L p q s.1)) =
        ∏ s : {s : Fin 4 // s ∉ L}, A s.1 (b s) (q s) := by
      refine Finset.prod_congr rfl fun s _ => ?_
      have hbs : combineIdx L a b s.1 = b s := by
        dsimp only [combineIdx]; rw [dite_eq_right s.2]
      have hqs : combineIdx L p q s.1 = q s := by
        dsimp only [combineIdx]; rw [dite_eq_right s.2]
      rw [hbs, hqs]
    rw [hLprod, hCprod, mul_assoc]
  have hRDM : reducedDensityMatrix Y L =
      (((tensorNormSq Y)⁻¹ : ℝ) : ℂ) • ((K * M) * (K * M).conjTranspose) := by
    ext a₁ a₂
    rw [c59_rdm_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, hKM]
  have hc : 0 ≤ (tensorNormSq Y)⁻¹ :=
    inv_nonneg.mpr (by
      rw [c59_tensorNormSq_eq_sum_normSq]
      exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have htr : ((((tensorNormSq Y)⁻¹ : ℝ) : ℂ) • ((K * M) * (K * M).conjTranspose)).trace.re = 1 := by
    rw [← hRDM]
    exact c58_rdm_trace_re_eq_one Y hY L
  change cutEntropy Y L ≤ 2 * (n : ℝ)
  rw [c4_cutEntropy_eq_rdm_entropy]
  calc (-∑ a, (reducedDensityMatrix_isHermitian Y L).eigenvalues a *
          Real.log ((reducedDensityMatrix_isHermitian Y L).eigenvalues a) / Real.log 2)
      ≤ (-∑ a, ((V.conjTranspose * reducedDensityMatrix Y L * V) a a).re *
          Real.log (((V.conjTranspose * reducedDensityMatrix Y L * V) a a).re) / Real.log 2) :=
        c56_hermitian_entropy_le_diag_shannon (reducedDensityMatrix Y L) V
          (reducedDensityMatrix_isHermitian Y L)
          (c3_reducedDensityMatrix_eigenvalues_nonneg Y L) hV1 hV2
    _ ≤ 2 * (n : ℝ) := by
        rw [hRDM]
        exact c58_conj_gram_diag_shannon_le_two_mul V K M (tensorNormSq Y)⁻¹ hc S Tset n
          hV2 hTcard htr hM hVK

lemma c59_D02_D13_pair_le (n : ℕ) (_hn : 1 ≤ n)
    (A : (s : Fin 4) → Matrix (Fin (powDim4 c57_dSum n s)) (Fin (powDim4 c57_dSum n s)) ℂ)
    (hA : localInvertible A) :
    cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {0, 1} ≤ 2 * (n : ℝ) ∧
    cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {1, 2} ≤ 2 * (n : ℝ) :=
  ⟨c59_pair_cut_le (by decide : (0 : Fin 4) ≠ 1) (tensorPow4 c57_D02_D13 n) A hA
      (c57_pair01ValidSet n) n (le_of_eq (c57_card_pair01ValidSet n))
      (fun x hx => (c57_support_pair_valid_pow n x hx).1),
   c59_pair_cut_le (by decide : (1 : Fin 4) ≠ 2) (tensorPow4 c57_D02_D13 n) A hA
      (c57_pair12ValidSet n) n (le_of_eq (c57_card_pair12ValidSet n))
      (fun x hx => (c57_support_pair_valid_pow n x hx).2)⟩

lemma c59_sing_weighted_diag_sum {dim : Fin 4 → ℕ} (Z : Tensor 4 dim) (s : Fin 4)
    (f : Fin (dim s) → ℝ) :
    ∑ a : (t : ({s} : Finset (Fin 4))) → Fin (dim t.1),
        f (a ⟨s, Finset.mem_singleton_self s⟩) * (reducedDensityMatrix Z {s} a a).re =
      (tensorNormSq Z)⁻¹ *
        ∑ y : (t : Fin 4) → Fin (dim t), f (y s) * Complex.normSq (Z y) := by
  have h1 :
      ∑ a : (t : ({s} : Finset (Fin 4))) → Fin (dim t.1),
          f (a ⟨s, Finset.mem_singleton_self s⟩) * (reducedDensityMatrix Z {s} a a).re =
        (tensorNormSq Z)⁻¹ *
          ∑ a : (t : ({s} : Finset (Fin 4))) → Fin (dim t.1),
            ∑ b : (t : {t : Fin 4 // t ∉ ({s} : Finset (Fin 4))}) → Fin (dim t.1),
              f (a ⟨s, Finset.mem_singleton_self s⟩) *
                Complex.normSq (Z (combineIdx {s} a b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [c59_rdm_diag_re_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1]
  congr 1
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (c59_splitEquiv ({s} : Finset (Fin 4))) _ _ fun p => ?_
  dsimp only [c59_splitEquiv, Equiv.coe_fn_mk]
  have hcomb : combineIdx ({s} : Finset (Fin 4)) p.1 p.2 s =
      p.1 ⟨s, Finset.mem_singleton_self s⟩ := by
    dsimp only [combineIdx]
    rw [dite_eq_left (Finset.mem_singleton_self s)]
  rw [hcomb]

lemma c59_sing_flag_entropy_le (n : ℕ) (s : Fin 4)
    (Z : Tensor 4 (powDim4 c57_dSum n)) (hZ : Z ≠ 0)
    (blk : Fin (powDim4 c57_dSum n s) → Fin (n + 1))
    (hcard : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun a => blk a = k)).card ≤
        (Finset.univ.filter (fun x => c57_singWeight s n x = k)).card) :
    cutEntropy Z {s} ≤
      Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 + 2 * (n : ℝ) -
        (tensorNormSq Z)⁻¹ *
          ∑ y : (t : Fin 4) → Fin (powDim4 c57_dSum n t),
            ((blk (y s)).1 : ℝ) * Complex.normSq (Z y) := by
  let α := (t : ({s} : Finset (Fin 4))) → Fin (powDim4 c57_dSum n t.1)
  let ev : α → Fin (powDim4 c57_dSum n s) := fun a => a ⟨s, Finset.mem_singleton_self s⟩
  let blk' : α → Fin (n + 1) := fun a => blk (ev a)
  let H := reducedDensityMatrix Z {s}
  have hev : Function.Injective ev := by
    intro a₁ a₂ h
    funext t
    rcases t with ⟨t, ht⟩
    have hts : t = s := Finset.mem_singleton.mp ht
    subst hts
    exact h
  have hblk_bd := c56_hermitian_entropy_le_block_rank (m := n + 1) (by omega) H 1
    (reducedDensityMatrix_isHermitian Z {s})
    (c3_reducedDensityMatrix_eigenvalues_nonneg Z {s})
    (c58_rdm_trace_re_eq_one Z hZ {s})
    (by simp only [Matrix.conjTranspose_one, Matrix.mul_one])
    (by simp only [Matrix.conjTranspose_one, Matrix.mul_one]) blk'
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hblk_bd
  have hnorm_nonneg : 0 ≤ (tensorNormSq Z)⁻¹ :=
    inv_nonneg.mpr (by
      rw [c59_tensorNormSq_eq_sum_normSq]
      exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm :
      ∑ k : Fin (n + 1),
        (∑ b ∈ Finset.univ.filter (fun b : α => blk' b = k), (H b b).re) *
          (Real.log ((Finset.univ.filter (fun b : α => blk' b = k)).card : ℝ) / Real.log 2) ≤
      ∑ k : Fin (n + 1),
        (∑ b ∈ Finset.univ.filter (fun b : α => blk' b = k), (H b b).re) *
          (2 * (n : ℝ) - (k.1 : ℝ)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hp0 : 0 ≤ ∑ b ∈ Finset.univ.filter (fun b : α => blk' b = k), (H b b).re := by
      refine Finset.sum_nonneg fun b _ => ?_
      rw [c59_rdm_diag_re_eq]
      exact mul_nonneg hnorm_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    have hch : Nat.choose n k.1 ≤ 2 ^ n := by
      rw [← Nat.sum_range_choose n]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr k.2)
    have hc1 : (Finset.univ.filter (fun b : α => blk' b = k)).card ≤
        (Finset.univ.filter (fun a => blk a = k)).card := by
      refine Finset.card_le_card_of_injOn ev ?_ (fun a₁ _ a₂ _ h => hev h)
      intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb
    have hc2 : (Finset.univ.filter (fun b : α => blk' b = k)).card ≤ 2 ^ (2 * n - k.1) := by
      calc (Finset.univ.filter (fun b : α => blk' b = k)).card
          ≤ (Finset.univ.filter (fun a => blk a = k)).card := hc1
        _ ≤ (Finset.univ.filter (fun x => c57_singWeight s n x = k)).card := hcard k
        _ = Nat.choose n k.1 * 2 ^ (n - k.1) := c57_card_singWeight_eq s n k
        _ ≤ 2 ^ n * 2 ^ (n - k.1) := Nat.mul_le_mul_right _ hch
        _ = 2 ^ (n + (n - k.1)) := (pow_add 2 n (n - k.1)).symm
        _ = 2 ^ (2 * n - k.1) := by congr 1; omega
    have hlog_k :
        Real.log ((Finset.univ.filter (fun b : α => blk' b = k)).card : ℝ) / Real.log 2 ≤
          2 * (n : ℝ) - (k.1 : ℝ) := by
      by_cases h0 : (Finset.univ.filter (fun b : α => blk' b = k)).card = 0
      · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]
        have hkr : (k.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
        linarith
      · have hpos : (0 : ℝ) < ((Finset.univ.filter (fun b : α => blk' b = k)).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hle_r : ((Finset.univ.filter (fun b : α => blk' b = k)).card : ℝ) ≤
            (2 : ℝ) ^ (2 * n - k.1) := by
          exact_mod_cast hc2
        have hl : Real.log ((Finset.univ.filter (fun b : α => blk' b = k)).card : ℝ) ≤
            ((2 * n - k.1 : ℕ) : ℝ) * Real.log 2 := by
          calc Real.log ((Finset.univ.filter (fun b : α => blk' b = k)).card : ℝ)
              ≤ Real.log ((2 : ℝ) ^ (2 * n - k.1)) := Real.log_le_log hpos hle_r
            _ = ((2 * n - k.1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * n - k.1)
        rw [div_le_iff₀ hlog2_pos]
        have hsub : ((2 * n - k.1 : ℕ) : ℝ) = 2 * (n : ℝ) - (k.1 : ℝ) := by
          rw [Nat.cast_sub (by omega : k.1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat]
        rw [← hsub]
        exact hl
    exact mul_le_mul_of_nonneg_left hlog_k hp0
  have hsum_p :
      ∑ k : Fin (n + 1),
        ∑ b ∈ Finset.univ.filter (fun b : α => blk' b = k), (H b b).re = 1 := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _]
    have htr : (H.trace).re = ∑ b : α, (H b b).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      rfl
    rw [← htr]
    exact c58_rdm_trace_re_eq_one Z hZ {s}
  have hsum_pk :
      ∑ k : Fin (n + 1),
        (∑ b ∈ Finset.univ.filter (fun b : α => blk' b = k), (H b b).re) * (k.1 : ℝ) =
      (tensorNormSq Z)⁻¹ *
        ∑ y : (t : Fin 4) → Fin (powDim4 c57_dSum n t),
          ((blk (y s)).1 : ℝ) * Complex.normSq (Z y) := by
    have h1 :
        ∑ k : Fin (n + 1),
          (∑ b ∈ Finset.univ.filter (fun b : α => blk' b = k), (H b b).re) * (k.1 : ℝ) =
        ∑ k : Fin (n + 1),
          ∑ b ∈ Finset.univ.filter (fun b : α => blk' b = k), ((blk' b).1 : ℝ) * (H b b).re := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [hb, mul_comm]
    rw [h1, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _]
    exact c59_sing_weighted_diag_sum Z s (fun a => ((blk a).1 : ℝ))
  have hlin :
      ∑ k : Fin (n + 1),
        (∑ b ∈ Finset.univ.filter (fun b : α => blk' b = k), (H b b).re) *
          (2 * (n : ℝ) - (k.1 : ℝ)) =
      2 * (n : ℝ) -
        (tensorNormSq Z)⁻¹ *
          ∑ y : (t : Fin 4) → Fin (powDim4 c57_dSum n t),
            ((blk (y s)).1 : ℝ) * Complex.normSq (Z y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_p, one_mul, hsum_pk]
  rw [c4_cutEntropy_eq_rdm_entropy]
  linarith

lemma c59_D02_D13_sing_sum_le (n : ℕ) (_hn : 1 ≤ n)
    (A : (s : Fin 4) → Matrix (Fin (powDim4 c57_dSum n s)) (Fin (powDim4 c57_dSum n s)) ℂ)
    (hA : localInvertible A) :
    cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {0} +
    cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {1} +
    cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {2} +
    cutEntropy (localFilterAct A (tensorPow4 c57_D02_D13 n)) {3} ≤
    4 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) + 6 * (n : ℝ) := by
  let T := tensorPow4 c57_D02_D13 n
  let Y := localFilterAct A T
  by_cases hY : Y = 0
  · change cutEntropy Y {0} + cutEntropy Y {1} + cutEntropy Y {2} + cutEntropy Y {3} ≤ _
    rw [hY, c50_cutEntropy_zero, c50_cutEntropy_zero, c50_cutEntropy_zero, c50_cutEntropy_zero]
    have hlog1 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [add_zero]
    positivity
  have hex : ∀ s : Fin 4,
      ∃ (V : Matrix (Fin (powDim4 c57_dSum n s)) (Fin (powDim4 c57_dSum n s)) ℂ)
        (blk : Fin (powDim4 c57_dSum n s) → Fin (n + 1)),
        V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1 ∧
        (∀ k : Fin (n + 1), (Finset.univ.filter (fun a => blk a = k)).card ≤
          (Finset.univ.filter (fun x => c57_singWeight s n x = k)).card) ∧
        (∀ y x, (blk y).1 < (c57_singWeight s n x).1 → (V.conjTranspose * A s) y x = 0) :=
    fun s => c57_flag_unitary_exists (A s) ((Matrix.isUnit_iff_isUnit_det (A s)).mp (hA s))
      (c57_singWeight s n)
  choose U blk hU1 hU2 hcard hvan using hex
  let Udag : (s : Fin 4) → Matrix (Fin (powDim4 c57_dSum n s))
      (Fin (powDim4 c57_dSum n s)) ℂ := fun s => (U s).conjTranspose
  let B : (s : Fin 4) → Matrix (Fin (powDim4 c57_dSum n s))
      (Fin (powDim4 c57_dSum n s)) ℂ := fun s => (U s).conjTranspose * A s
  let Z := localFilterAct B T
  have hZ_eq : Z = localFilterAct Udag Y := (c46_localFilterAct_mul Udag A T).symm
  have hUdag : ∀ s, Udag s * (Udag s).conjTranspose = 1 ∧
      (Udag s).conjTranspose * Udag s = 1 :=
    fun s => by simp only [Udag, Matrix.conjTranspose_conjTranspose]; exact ⟨hU1 s, hU2 s⟩
  have hcut : ∀ s : Fin 4, cutEntropy Y {s} = cutEntropy Z {s} := by
    intro s
    rw [hZ_eq, c37_cutEntropy_localFilterAct_unitary Udag hUdag Y {s}]
  have hZ_ne : Z ≠ 0 := by
    intro hZ0
    have hUZ : localFilterAct U Z = Y := by
      rw [hZ_eq, c46_localFilterAct_mul]
      have h1 : (fun s => U s * Udag s) =
          (fun s => (1 : Matrix (Fin (powDim4 c57_dSum n s))
            (Fin (powDim4 c57_dSum n s)) ℂ)) :=
        funext fun s => hU2 s
      rw [h1, c59_localFilterAct_one]
    have hUZ0 : localFilterAct U Z = 0 := by
      funext y
      simp only [localFilterAct, hZ0, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact hY (hUZ.symm.trans hUZ0)
  have hnorm_pos : 0 < tensorNormSq Z := by
    rw [c59_tensorNormSq_eq_sum_normSq]
    have hexZ : ∃ y, Z y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hZ_ne (funext hall)
    rcases hexZ with ⟨y, hy⟩
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hy)
      (Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ y))
  let E : Fin 4 → ℝ := fun s =>
    (tensorNormSq Z)⁻¹ *
      ∑ y : (t : Fin 4) → Fin (powDim4 c57_dSum n t),
        ((blk s (y s)).1 : ℝ) * Complex.normSq (Z y)
  have hb0 := c59_sing_flag_entropy_le n 0 Z hZ_ne (blk 0) (hcard 0)
  have hb1 := c59_sing_flag_entropy_le n 1 Z hZ_ne (blk 1) (hcard 1)
  have hb2 := c59_sing_flag_entropy_le n 2 Z hZ_ne (blk 2) (hcard 2)
  have hb3 := c59_sing_flag_entropy_le n 3 Z hZ_ne (blk 3) (hcard 3)
  have hE_eq : E 0 + E 1 + E 2 + E 3 =
      (tensorNormSq Z)⁻¹ *
        ∑ y : (t : Fin 4) → Fin (powDim4 c57_dSum n t),
          (((blk 0 (y 0)).1 : ℝ) + ((blk 1 (y 1)).1 : ℝ) +
            ((blk 2 (y 2)).1 : ℝ) + ((blk 3 (y 3)).1 : ℝ)) * Complex.normSq (Z y) := by
    simp only [E, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hsum_le :
      (2 * (n : ℝ)) * tensorNormSq Z ≤
        ∑ y : (t : Fin 4) → Fin (powDim4 c57_dSum n t),
          (((blk 0 (y 0)).1 : ℝ) + ((blk 1 (y 1)).1 : ℝ) +
            ((blk 2 (y 2)).1 : ℝ) + ((blk 3 (y 3)).1 : ℝ)) * Complex.normSq (Z y) := by
    rw [c59_tensorNormSq_eq_sum_normSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hZy : Z y = 0
    · rw [hZy, map_zero, mul_zero, mul_zero]
    · have h01 : n ≤ (blk 0 (y 0)).1 + (blk 1 (y 1)).1 := by
        by_contra hlt
        push Not at hlt
        exact hZy (c57_flag_contract_vanish_01 n B blk hvan y hlt)
      have h23 : n ≤ (blk 2 (y 2)).1 + (blk 3 (y 3)).1 := by
        by_contra hlt
        push Not at hlt
        exact hZy (c57_flag_contract_vanish_23 n B blk hvan y hlt)
      have hge : 2 * (n : ℝ) ≤
          ((blk 0 (y 0)).1 : ℝ) + ((blk 1 (y 1)).1 : ℝ) +
            ((blk 2 (y 2)).1 : ℝ) + ((blk 3 (y 3)).1 : ℝ) := by
        exact_mod_cast (by omega : 2 * n ≤ (blk 0 (y 0)).1 + (blk 1 (y 1)).1 +
          (blk 2 (y 2)).1 + (blk 3 (y 3)).1)
      exact mul_le_mul_of_nonneg_right hge (Complex.normSq_nonneg _)
  have hE : 2 * (n : ℝ) ≤ E 0 + E 1 + E 2 + E 3 := by
    rw [hE_eq]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnorm_pos.le)
    calc 2 * (n : ℝ) = (tensorNormSq Z)⁻¹ * (2 * (n : ℝ) * tensorNormSq Z) := by
            field_simp [hnorm_pos.ne']
      _ ≤ _ := hmul
  change cutEntropy Y {0} + cutEntropy Y {1} + cutEntropy Y {2} + cutEntropy Y {3} ≤ _
  rw [hcut 0, hcut 1, hcut 2, hcut 3]
  linarith

theorem c59_regZeta_D02_directSum_D13 :
    c55_regZeta (directSum D02 D13) =
      c55_regZeta D02 + c55_regZeta D13 := by
  rw [← c58_D02_D13_eq_directSum]
  exact (c58_regZeta_D02_directSum_D13_of_bounds c59_D02_D13_sing_sum_le c59_D02_D13_pair_le).2

lemma c60_D02_ne_zero (q : ℕ) (hq : 1 ≤ q) : D02q q ≠ 0 := by
  intro h
  let x : (s : Fin 4) → Fin (dimD02q q s)
    | 0 => ⟨0, show 0 < q by omega⟩
    | 1 => ⟨0, show 0 < 1 by omega⟩
    | 2 => ⟨0, show 0 < q by omega⟩
    | 3 => ⟨0, show 0 < 1 by omega⟩
  have hx : D02q q x = 0 := congrFun h x
  have h1 : D02q q x = 1 := by simp only [D02q, x, ↓reduceIte]
  exact one_ne_zero (h1.symm.trans hx)

lemma c60_D13_ne_zero (q : ℕ) (hq : 1 ≤ q) : D13q q ≠ 0 := by
  intro h
  let x : (s : Fin 4) → Fin (dimD13q q s)
    | 0 => ⟨0, show 0 < 1 by omega⟩
    | 1 => ⟨0, show 0 < q by omega⟩
    | 2 => ⟨0, show 0 < 1 by omega⟩
    | 3 => ⟨0, show 0 < q by omega⟩
  have hx : D13q q x = 0 := congrFun h x
  have h1 : D13q q x = 1 := by simp only [D13q, x, ↓reduceIte]
  exact one_ne_zero (h1.symm.trans hx)

lemma c60_choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · calc Nat.choose n k
        ≤ ∑ i ∈ Finset.range (n + 1), Nat.choose n i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

lemma c60_log2_choose_mul_pow_le (n k q : ℕ) (hk : k ≤ n) (hq : 1 ≤ q) :
    Real.log ((Nat.choose n k * q ^ (n - k) : ℕ) : ℝ) / Real.log 2 ≤
      (n : ℝ) + ((n : ℝ) - (k : ℝ)) * (Real.log (q : ℝ) / Real.log 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : (0 : ℝ) < ((Nat.choose n k * q ^ (n - k) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hk) (Nat.pow_pos (by omega))
  have hle_nat : Nat.choose n k * q ^ (n - k) ≤ 2 ^ n * q ^ (n - k) :=
    Nat.mul_le_mul_right _ (c60_choose_le_two_pow n k)
  have hle : ((Nat.choose n k * q ^ (n - k) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * (q : ℝ) ^ (n - k) := by
    exact_mod_cast hle_nat
  have hlog_le : Real.log ((Nat.choose n k * q ^ (n - k) : ℕ) : ℝ) ≤
      Real.log ((2 : ℝ) ^ n * (q : ℝ) ^ (n - k)) := Real.log_le_log hpos hle
  have hlog_rhs : Real.log ((2 : ℝ) ^ n * (q : ℝ) ^ (n - k)) =
      (n : ℝ) * Real.log 2 + ((n : ℝ) - (k : ℝ)) * Real.log (q : ℝ) := by
    rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity)),
      Real.log_pow, Real.log_pow, Nat.cast_sub hk]
  rw [hlog_rhs] at hlog_le
  rw [div_le_iff₀ hlog2]
  have hmul : ((n : ℝ) + ((n : ℝ) - (k : ℝ)) * (Real.log (q : ℝ) / Real.log 2)) * Real.log 2 =
      (n : ℝ) * Real.log 2 + ((n : ℝ) - (k : ℝ)) * Real.log (q : ℝ) := by
    field_simp [ne_of_gt hlog2]
  linarith

def c61_dSum (q : ℕ) : Fin 4 → ℕ :=
  fun s => dimD02q q s + dimD13q q s

def c61_isSing (q : ℕ) (s : Fin 4) (a : Fin (c61_dSum q s)) : Bool :=
  match s with
  | ⟨0, _⟩ => decide (a.1 = q)
  | ⟨1, _⟩ => decide (a.1 = 0)
  | ⟨2, _⟩ => decide (a.1 = q)
  | ⟨3, _⟩ => decide (a.1 = 0)

lemma c61_card_isSing_true (q : ℕ) (s : Fin 4) :
    (Finset.univ.filter (fun a : Fin (c61_dSum q s) => c61_isSing q s a = true)).card = 1 := by
  fin_cases s
  · change (Finset.univ.filter (fun a : Fin (c61_dSum q 0) => c61_isSing q 0 a = true)).card = 1
    have h : Finset.univ.filter (fun a : Fin (c61_dSum q 0) => c61_isSing q 0 a = true) =
        {⟨q, by show q < q + 1; omega⟩} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        c61_isSing, decide_eq_true_eq, Fin.ext_iff]
    rw [h, Finset.card_singleton]
  · change (Finset.univ.filter (fun a : Fin (c61_dSum q 1) => c61_isSing q 1 a = true)).card = 1
    have h : Finset.univ.filter (fun a : Fin (c61_dSum q 1) => c61_isSing q 1 a = true) =
        {⟨0, by show 0 < 1 + q; omega⟩} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        c61_isSing, decide_eq_true_eq, Fin.ext_iff]
    rw [h, Finset.card_singleton]
  · change (Finset.univ.filter (fun a : Fin (c61_dSum q 2) => c61_isSing q 2 a = true)).card = 1
    have h : Finset.univ.filter (fun a : Fin (c61_dSum q 2) => c61_isSing q 2 a = true) =
        {⟨q, by show q < q + 1; omega⟩} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        c61_isSing, decide_eq_true_eq, Fin.ext_iff]
    rw [h, Finset.card_singleton]
  · change (Finset.univ.filter (fun a : Fin (c61_dSum q 3) => c61_isSing q 3 a = true)).card = 1
    have h : Finset.univ.filter (fun a : Fin (c61_dSum q 3) => c61_isSing q 3 a = true) =
        {⟨0, by show 0 < 1 + q; omega⟩} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        c61_isSing, decide_eq_true_eq, Fin.ext_iff]
    rw [h, Finset.card_singleton]

lemma c61_card_isSing_false (q : ℕ) (s : Fin 4) :
    (Finset.univ.filter (fun a : Fin (c61_dSum q s) => c61_isSing q s a = false)).card = q := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun a : Fin (c61_dSum q s) => c61_isSing q s a = true))
      (Finset.univ.filter (fun a : Fin (c61_dSum q s) => c61_isSing q s a = false)) := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion :
      (Finset.univ.filter (fun a : Fin (c61_dSum q s) => c61_isSing q s a = true)) ∪
      (Finset.univ.filter (fun a : Fin (c61_dSum q s) => c61_isSing q s a = false)) =
      Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases c61_isSing q s a <;> simp
  have hcard := congr_arg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, c61_card_isSing_true,
    Finset.card_univ, Fintype.card_fin] at hcard
  have hdim : c61_dSum q s = q + 1 := by
    fin_cases s
    · rfl
    · exact Nat.add_comm 1 q
    · rfl
    · exact Nat.add_comm 1 q
  omega

lemma c61_finset_neg_sum_mul_log_le {α : Type*} (S : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ S, 0 ≤ p a) :
    - ∑ a ∈ S, p a * Real.log (p a) ≤
      - ((∑ a ∈ S, p a) * Real.log (∑ a ∈ S, p a)) +
        (∑ a ∈ S, p a) * Real.log (S.card : ℝ) := by
  set W : ℝ := ∑ a ∈ S, p a
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg hp
  by_cases hW0 : W = 0
  · have hp0 : ∀ a ∈ S, p a = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hW0
    have hsum0 : ∑ a ∈ S, p a * Real.log (p a) = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [hp0 a ha, zero_mul]
    rw [hsum0, hW0]; simp only [zero_mul, neg_zero, add_zero, le_refl]
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nonneg (Ne.symm hW0)
    have hM_pos : 0 < (S.card : ℝ) := by
      rcases S.eq_empty_or_nonempty with hSe | hS_ne
      · exact absurd (by show ∑ a ∈ S, p a = 0; rw [hSe, Finset.sum_empty]) hW0
      · exact Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
    have hterm : ∀ a ∈ S,
        p a * (Real.log W - Real.log (S.card : ℝ) - Real.log (p a)) ≤ W / (S.card : ℝ) - p a := by
      intro a ha
      by_cases hpa : p a = 0
      · rw [hpa, zero_mul, sub_zero]; exact div_nonneg hW_pos.le hM_pos.le
      · have hpa_pos : 0 < p a := lt_of_le_of_ne (hp a ha) (Ne.symm hpa)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hW_pos (mul_pos hM_pos hpa_pos))
        rw [Real.log_div hW_pos.ne' (mul_pos hM_pos hpa_pos).ne',
          Real.log_mul hM_pos.ne' hpa_pos.ne'] at hlog
        have hlog' : Real.log W - Real.log (S.card : ℝ) - Real.log (p a) ≤
            W / ((S.card : ℝ) * p a) - 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hlog' hpa_pos.le
        have hcalc : p a * (W / ((S.card : ℝ) * p a) - 1) = W / (S.card : ℝ) - p a := by
          field_simp [hM_pos.ne', hpa_pos.ne']
        rw [hcalc] at hmul; exact hmul
    have hsum := Finset.sum_le_sum hterm
    have hlhs : ∑ a ∈ S, p a * (Real.log W - Real.log (S.card : ℝ) - Real.log (p a)) =
        W * Real.log W - W * Real.log (S.card : ℝ) - ∑ a ∈ S, p a * Real.log (p a) := by
      calc ∑ a ∈ S, p a * (Real.log W - Real.log (S.card : ℝ) - Real.log (p a))
          = ∑ a ∈ S, (p a * Real.log W - p a * Real.log (S.card : ℝ) - p a * Real.log (p a)) :=
              Finset.sum_congr rfl fun a _ => by ring
        _ = (∑ a ∈ S, p a * Real.log W) - (∑ a ∈ S, p a * Real.log (S.card : ℝ)) -
              ∑ a ∈ S, p a * Real.log (p a) := by rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        _ = W * Real.log W - W * Real.log (S.card : ℝ) - ∑ a ∈ S, p a * Real.log (p a) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hrhs : ∑ a ∈ S, (W / (S.card : ℝ) - p a) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcancel : (S.card : ℝ) * (W / (S.card : ℝ)) = W := by field_simp [hM_pos.ne']
      rw [hcancel]; exact sub_self W
    linarith

lemma c61_shannon_block_flag_le {α : Type*} [Fintype α]
    (n q : ℕ) (hq : 1 ≤ q) (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a : α, p a = 1)
    (blk : α → Fin (n + 1))
    (hcard : ∀ j : Fin (n + 1),
      (Finset.univ.filter (fun a => blk a = j)).card ≤ Nat.choose n j.1 * q ^ (n - j.1)) :
    (- ∑ a : α, p a * Real.log (p a)) / Real.log 2 ≤
      Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 + (n : ℝ) +
        ((n : ℝ) - ∑ a : α, ((blk a).1 : ℝ) * p a) * (Real.log (q : ℝ) / Real.log 2) := by
  let S : Fin (n + 1) → Finset α := fun j => Finset.univ.filter (fun a => blk a = j)
  let W : Fin (n + 1) → ℝ := fun j => ∑ a ∈ S j, p a
  have hW_nn : ∀ j, 0 ≤ W j := fun j => Finset.sum_nonneg fun a _ => hp a
  have hfib : ∀ f : α → ℝ, ∑ j : Fin (n + 1), ∑ a ∈ S j, f a = ∑ a : α, f a := by
    intro f
    calc ∑ j : Fin (n + 1), ∑ a ∈ S j, f a
        = ∑ j : Fin (n + 1), ∑ a : α, if blk a = j then f a else 0 :=
            Finset.sum_congr rfl fun j _ => by rw [Finset.sum_filter]
      _ = ∑ a : α, ∑ j : Fin (n + 1), if blk a = j then f a else 0 := Finset.sum_comm
      _ = ∑ a : α, f a := Finset.sum_congr rfl fun a _ => by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hW_sum : ∑ j : Fin (n + 1), W j = 1 := (hfib p).trans hsum
  have hplog : - ∑ a : α, p a * Real.log (p a) =
      ∑ j : Fin (n + 1), - ∑ a ∈ S j, p a * Real.log (p a) := by
    rw [← hfib (fun a => p a * Real.log (p a)), ← Finset.sum_neg_distrib]
  have hmean : ∑ j : Fin (n + 1), W j * (j.1 : ℝ) = ∑ a : α, ((blk a).1 : ℝ) * p a := by
    rw [← hfib (fun a => ((blk a).1 : ℝ) * p a)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [W]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]; ring
  have hblock : ∀ j : Fin (n + 1),
      - ∑ a ∈ S j, p a * Real.log (p a) ≤
        - (W j * Real.log (W j)) + W j * Real.log ((Nat.choose n j.1 * q ^ (n - j.1) : ℕ) : ℝ) := by
    intro j
    have h1 := c61_finset_neg_sum_mul_log_le (S j) p (fun a _ => hp a)
    change - ∑ a ∈ S j, p a * Real.log (p a) ≤
      - (W j * Real.log (W j)) + W j * Real.log ((S j).card : ℝ) at h1
    have h2 : W j * Real.log ((S j).card : ℝ) ≤
        W j * Real.log ((Nat.choose n j.1 * q ^ (n - j.1) : ℕ) : ℝ) := by
      by_cases h0 : (S j).card = 0
      · have hW0 : W j = 0 := by dsimp only [W]; rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
        rw [hW0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) (Nat.cast_le.mpr (hcard j)))
          (hW_nn j)
    linarith
  have houter : - ∑ j : Fin (n + 1), W j * Real.log (W j) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    have h1 := c61_finset_neg_sum_mul_log_le Finset.univ W (fun j _ => hW_nn j)
    rw [hW_sum, Real.log_one, mul_zero, neg_zero, zero_add, one_mul,
      Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_blk : - ∑ a : α, p a * Real.log (p a) ≤
      Real.log ((n + 1 : ℕ) : ℝ) +
        ∑ j : Fin (n + 1), W j * Real.log ((Nat.choose n j.1 * q ^ (n - j.1) : ℕ) : ℝ) := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hblock j
    rw [← hplog, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1
    linarith
  have hdiv : (- ∑ a : α, p a * Real.log (p a)) / Real.log 2 ≤
      Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 +
        ∑ j : Fin (n + 1), W j * (Real.log ((Nat.choose n j.1 * q ^ (n - j.1) : ℕ) : ℝ) / Real.log 2) := by
    have h1 := div_le_div_of_nonneg_right hsum_blk hlog2.le
    rw [add_div, Finset.sum_div] at h1
    refine h1.trans_eq ?_; congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [mul_div_assoc]
  have htail :
      ∑ j : Fin (n + 1), W j * (Real.log ((Nat.choose n j.1 * q ^ (n - j.1) : ℕ) : ℝ) / Real.log 2) ≤
        (n : ℝ) + ((n : ℝ) - ∑ a : α, ((blk a).1 : ℝ) * p a) * (Real.log (q : ℝ) / Real.log 2) := by
    calc ∑ j : Fin (n + 1), W j * (Real.log ((Nat.choose n j.1 * q ^ (n - j.1) : ℕ) : ℝ) / Real.log 2)
        ≤ ∑ j : Fin (n + 1), W j * ((n : ℝ) + ((n : ℝ) - (j.1 : ℝ)) * (Real.log (q : ℝ) / Real.log 2)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (c60_log2_choose_mul_pow_le n j.1 q (Nat.le_of_lt_succ j.2) hq) (hW_nn j)
      _ = ∑ j : Fin (n + 1), (W j * (n : ℝ) + (W j * (n : ℝ) - W j * (j.1 : ℝ)) * (Real.log (q : ℝ) / Real.log 2)) :=
            Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin (n + 1), W j) * (n : ℝ) +
            ((∑ j : Fin (n + 1), W j) * (n : ℝ) - ∑ j : Fin (n + 1), W j * (j.1 : ℝ)) *
              (Real.log (q : ℝ) / Real.log 2) := by
            rw [Finset.sum_add_distrib]; congr 1
            · rw [Finset.sum_mul]
            · rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
      _ = (n : ℝ) + ((n : ℝ) - ∑ a : α, ((blk a).1 : ℝ) * p a) * (Real.log (q : ℝ) / Real.log 2) := by
            rw [hW_sum, one_mul, hmean]
  linarith

lemma c62_sing_diag_shannon_le_gen {dim : Fin 4 → ℕ} (n q : ℕ) (hq : 1 ≤ q) (s : Fin 4)
    (Z : Tensor 4 dim) (hZ : Z ≠ 0)
    (blk : Fin (dim s) → Fin (n + 1))
    (hcard : ∀ j : Fin (n + 1),
      (Finset.univ.filter (fun a => blk a = j)).card ≤ Nat.choose n j.1 * q ^ (n - j.1)) :
    (- ∑ a : (t : ({s} : Finset (Fin 4))) → Fin (dim t.1),
        (reducedDensityMatrix Z {s} a a).re *
          Real.log ((reducedDensityMatrix Z {s} a a).re)) / Real.log 2 ≤
      Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 + (n : ℝ) +
        ((n : ℝ) - (tensorNormSq Z)⁻¹ *
          ∑ y : (t : Fin 4) → Fin (dim t),
            ((blk (y s)).1 : ℝ) * Complex.normSq (Z y)) *
        (Real.log (q : ℝ) / Real.log 2) := by
  have hnorm_nn : 0 ≤ tensorNormSq Z := by
    rw [c59_tensorNormSq_eq_sum_normSq]
    exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hp : ∀ a : (t : ({s} : Finset (Fin 4))) → Fin (dim t.1),
      0 ≤ (reducedDensityMatrix Z {s} a a).re := by
    intro a
    rw [c59_rdm_diag_re_eq]
    exact mul_nonneg (inv_nonneg.mpr hnorm_nn)
      (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  have hsum : ∑ a : (t : ({s} : Finset (Fin 4))) → Fin (dim t.1),
      (reducedDensityMatrix Z {s} a a).re = 1 := by
    have htr := c58_rdm_trace_re_eq_one Z hZ {s}
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum] at htr
    exact htr
  let e : ((t : ({s} : Finset (Fin 4))) → Fin (dim t.1)) ≃ Fin (dim s) :=
    { toFun := fun a => a ⟨s, Finset.mem_singleton_self s⟩
      invFun := fun v t => Fin.cast (congrArg dim (Finset.mem_singleton.mp t.2).symm) v
      left_inv := fun a => by
        funext t
        rcases t with ⟨t', ht'⟩
        have hts : t' = s := Finset.mem_singleton.mp ht'
        subst hts
        rfl
      right_inv := fun v => rfl }
  have hcard' : ∀ j : Fin (n + 1),
      (Finset.univ.filter (fun a : (t : ({s} : Finset (Fin 4))) → Fin (dim t.1) =>
        blk (a ⟨s, Finset.mem_singleton_self s⟩) = j)).card ≤
      Nat.choose n j.1 * q ^ (n - j.1) := by
    intro j
    have heq : (Finset.univ.filter (fun a : (t : ({s} : Finset (Fin 4))) → Fin (dim t.1) =>
        blk (a ⟨s, Finset.mem_singleton_self s⟩) = j)).card =
      (Finset.univ.filter (fun a : Fin (dim s) => blk a = j)).card := by
      refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha
      · intro a₁ _ a₂ _ h
        exact e.injective h
      · intro b hb
        refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        simpa [e] using hb
    rw [heq]
    exact hcard j
  have hmain := c61_shannon_block_flag_le n q hq
    (fun a => (reducedDensityMatrix Z {s} a a).re) hp hsum
    (fun a => blk (a ⟨s, Finset.mem_singleton_self s⟩)) hcard'
  have hw := c59_sing_weighted_diag_sum Z s (fun v => ((blk v).1 : ℝ))
  rw [hw] at hmain
  exact hmain

def c62_singWeight (q : ℕ) (s : Fin 4) (n : ℕ)
    (x : Fin (powDim4 (c61_dSum q) n s)) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (fun j : Fin n =>
      c61_isSing q s (c41_powIdxEquiv (c61_dSum q) n s x j) = true)).card,
   Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩

lemma c62_card_singWeight_eq (q : ℕ) (s : Fin 4) (n : ℕ) (k : Fin (n + 1)) :
    (Finset.univ.filter (fun x : Fin (powDim4 (c61_dSum q) n s) =>
      c62_singWeight q s n x = k)).card = Nat.choose n k.1 * q ^ (n - k.1) := by
  let e := c41_powIdxEquiv (c61_dSum q) n s
  have hbij : (Finset.univ.filter (fun x : Fin (powDim4 (c61_dSum q) n s) =>
      c62_singWeight q s n x = k)).card =
      (Finset.univ.filter (fun f : Fin n → Fin (c61_dSum q s) =>
        (Finset.univ.filter (fun j : Fin n => c61_isSing q s (f j) = true)).card = k.1)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact congrArg Fin.val hx
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro f hf
      refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      apply Fin.ext
      simpa [c62_singWeight, e] using hf
  rw [hbij]
  have hpart :
      (Finset.univ.filter (fun f : Fin n → Fin (c61_dSum q s) =>
        (Finset.univ.filter (fun j : Fin n => c61_isSing q s (f j) = true)).card = k.1)).card =
      ∑ I ∈ Finset.powersetCard k.1 (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun f : Fin n → Fin (c61_dSum q s) =>
          Finset.univ.filter (fun j : Fin n => c61_isSing q s (f j) = true) = I)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨I, hI, hEq⟩ => hEq ▸ hI⟩
    · intro I _ J _ hIJ
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hfI hfJ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfI hfJ
      exact hIJ (hfI.symm.trans hfJ)
  rw [hpart]
  have hfiber : ∀ I ∈ Finset.powersetCard k.1 (Finset.univ : Finset (Fin n)),
      (Finset.univ.filter (fun f : Fin n → Fin (c61_dSum q s) =>
        Finset.univ.filter (fun j : Fin n => c61_isSing q s (f j) = true) = I)).card =
      q ^ (n - k.1) := by
    intro I hI
    have hIcard : I.card = k.1 := (Finset.mem_powersetCard.mp hI).2
    let S : Fin n → Finset (Fin (c61_dSum q s)) := fun j =>
      if j ∈ I then Finset.univ.filter (fun a => c61_isSing q s a = true)
      else Finset.univ.filter (fun a => c61_isSing q s a = false)
    have hset : Finset.univ.filter (fun f : Fin n → Fin (c61_dSum q s) =>
        Finset.univ.filter (fun j : Fin n => c61_isSing q s (f j) = true) = I) =
        Fintype.piFinset S := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
      constructor
      · intro hEq j
        by_cases hj : j ∈ I
        · simp only [hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          have : j ∈ Finset.univ.filter (fun j : Fin n => c61_isSing q s (f j) = true) :=
            hEq.symm ▸ hj
          exact (Finset.mem_filter.mp this).2
        · simp only [hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          have hnot : j ∉ Finset.univ.filter (fun j : Fin n => c61_isSing q s (f j) = true) :=
            hEq.symm ▸ hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          cases hb : c61_isSing q s (f j)
          · rfl
          · exact absurd hb hnot
      · intro hmem
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj := hmem j
        by_cases hI' : j ∈ I
        · simp only [hI', ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨fun _ => hI', fun _ => hj⟩
        · simp only [hI', ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨fun ht => absurd (hj.symm.trans ht) (by decide), fun h => absurd h hI'⟩
    rw [hset, Fintype.card_piFinset]
    have hprod : (∏ j : Fin n, (S j).card) = ∏ j : Fin n, if j ∈ I then 1 else q := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases hj : j ∈ I
      · simp only [S, hj, ↓reduceIte, c61_card_isSing_true]
      · simp only [S, hj, ↓reduceIte, c61_card_isSing_false]
    rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hcomp : (Finset.univ.filter (fun j : Fin n => j ∉ I)).card = n - k.1 := by
      have hcompl : Finset.univ.filter (fun j : Fin n => j ∉ I) = Iᶜ := by
        ext j; simp
      rw [hcompl, Finset.card_compl, Fintype.card_fin, hIcard]
    rw [hcomp]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma c62_sing_diag_shannon_sum_le_gen {dim : Fin 4 → ℕ} (n q : ℕ) (hq : 1 ≤ q)
    (Z : Tensor 4 dim) (hZ : Z ≠ 0) (blk : (s : Fin 4) → Fin (dim s) → Fin (n + 1))
    (hcard : ∀ (s : Fin 4) (j : Fin (n + 1)),
      (Finset.univ.filter (fun a => blk s a = j)).card ≤ Nat.choose n j.1 * q ^ (n - j.1))
    (hsupp : ∀ y : (t : Fin 4) → Fin (dim t), Z y ≠ 0 →
      2 * n ≤ (blk 0 (y 0)).1 + (blk 1 (y 1)).1 + (blk 2 (y 2)).1 + (blk 3 (y 3)).1) :
    ∑ s : Fin 4, (- ∑ a : (t : ({s} : Finset (Fin 4))) → Fin (dim t.1),
        (reducedDensityMatrix Z {s} a a).re *
          Real.log ((reducedDensityMatrix Z {s} a a).re)) / Real.log 2 ≤
      4 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) +
        (n : ℝ) * (4 + 2 * (Real.log (q : ℝ) / Real.log 2)) := by
  let L : ℝ := Real.log (q : ℝ) / Real.log 2
  let E : ℝ := (tensorNormSq Z)⁻¹ * ∑ y : (t : Fin 4) → Fin (dim t),
    (((blk 0 (y 0)).1 : ℝ) + ((blk 1 (y 1)).1 : ℝ) +
      ((blk 2 (y 2)).1 : ℝ) + ((blk 3 (y 3)).1 : ℝ)) * Complex.normSq (Z y)
  have hsum_le : ∑ s : Fin 4, (- ∑ a : (t : ({s} : Finset (Fin 4))) → Fin (dim t.1),
        (reducedDensityMatrix Z {s} a a).re *
          Real.log ((reducedDensityMatrix Z {s} a a).re)) / Real.log 2 ≤
      ∑ s : Fin 4, (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 + (n : ℝ) +
        ((n : ℝ) - (tensorNormSq Z)⁻¹ * ∑ y : (t : Fin 4) → Fin (dim t),
          ((blk s (y s)).1 : ℝ) * Complex.normSq (Z y)) * L) :=
    Finset.sum_le_sum (fun s _ => c62_sing_diag_shannon_le_gen n q hq s Z hZ (blk s) (hcard s))
  have hnorm_pos : 0 < tensorNormSq Z := by
    rw [c59_tensorNormSq_eq_sum_normSq]
    have hex : ∃ y, Z y ≠ 0 := by
      by_contra hall; apply hZ; funext y; by_contra hy; exact hall ⟨y, hy⟩
    rcases hex with ⟨y₀, hy₀⟩
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hy₀)
      (Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (Z y)) (Finset.mem_univ y₀))
  have hpt : 2 * (n : ℝ) * tensorNormSq Z ≤ ∑ y : (t : Fin 4) → Fin (dim t),
      (((blk 0 (y 0)).1 : ℝ) + ((blk 1 (y 1)).1 : ℝ) +
        ((blk 2 (y 2)).1 : ℝ) + ((blk 3 (y 3)).1 : ℝ)) * Complex.normSq (Z y) := by
    rw [c59_tensorNormSq_eq_sum_normSq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun y _ => ?_)
    by_cases hy : Z y = 0
    · simp only [hy, map_zero, mul_zero, le_refl]
    · have hle : ((2 * n : ℕ) : ℝ) ≤ (((blk 0 (y 0)).1 + (blk 1 (y 1)).1 +
          (blk 2 (y 2)).1 + (blk 3 (y 3)).1 : ℕ) : ℝ) := Nat.cast_le.mpr (hsupp y hy)
      push_cast at hle
      exact mul_le_mul_of_nonneg_right hle (Complex.normSq_nonneg _)
  have hexp : 2 * (n : ℝ) ≤ E := by
    have hmul := mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr hnorm_pos.le)
    have hcancel : (tensorNormSq Z)⁻¹ * (2 * (n : ℝ) * tensorNormSq Z) = 2 * (n : ℝ) := by
      calc (tensorNormSq Z)⁻¹ * (2 * (n : ℝ) * tensorNormSq Z)
          = 2 * (n : ℝ) * ((tensorNormSq Z)⁻¹ * tensorNormSq Z) := by ring
        _ = 2 * (n : ℝ) := by rw [inv_mul_cancel₀ hnorm_pos.ne', mul_one]
    dsimp only [E]; linarith
  have hsum_exp : ∑ s : Fin 4, (tensorNormSq Z)⁻¹ * ∑ y : (t : Fin 4) → Fin (dim t),
        ((blk s (y s)).1 : ℝ) * Complex.normSq (Z y) = E := by
    dsimp only [E]
    rw [Fin.sum_univ_four, ← mul_add, ← mul_add, ← mul_add,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl (fun y _ => by ring)
  have hrhs : ∑ s : Fin 4, (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 + (n : ℝ) +
        ((n : ℝ) - (tensorNormSq Z)⁻¹ * ∑ y : (t : Fin 4) → Fin (dim t),
          ((blk s (y s)).1 : ℝ) * Complex.normSq (Z y)) * L) =
      4 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) + 4 * (n : ℝ) + (4 * (n : ℝ) - E) * L := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum_exp,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have hlogq : 0 ≤ L :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hq)) (Real.log_pos (by norm_num)).le
  have hlog_step : (4 * (n : ℝ) - E) * L ≤ (2 * (n : ℝ)) * L :=
    mul_le_mul_of_nonneg_right (by linarith) hlogq
  have hring : (n : ℝ) * (4 + 2 * L) = 4 * (n : ℝ) + (2 * (n : ℝ)) * L := by ring
  change _ ≤ 4 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) + (n : ℝ) * (4 + 2 * L)
  linarith

lemma c62_sing_diag_shannon_sum_le_dSum (n q : ℕ) (hq : 1 ≤ q)
    (Z : Tensor 4 (powDim4 (c61_dSum q) n)) (hZ : Z ≠ 0)
    (blk : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s) → Fin (n + 1))
    (hcard : ∀ (s : Fin 4) (j : Fin (n + 1)),
      (Finset.univ.filter (fun a => blk s a = j)).card ≤
        (Finset.univ.filter (fun x => c62_singWeight q s n x = j)).card)
    (hsupp : ∀ y : (t : Fin 4) → Fin (powDim4 (c61_dSum q) n t), Z y ≠ 0 →
      2 * n ≤ (blk 0 (y 0)).1 + (blk 1 (y 1)).1 + (blk 2 (y 2)).1 + (blk 3 (y 3)).1) :
    ∑ s : Fin 4, (- ∑ a : (t : ({s} : Finset (Fin 4))) → Fin (powDim4 (c61_dSum q) n t.1),
        (reducedDensityMatrix Z {s} a a).re *
          Real.log ((reducedDensityMatrix Z {s} a a).re)) / Real.log 2 ≤
      4 * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) +
        (n : ℝ) * (4 + 2 * (Real.log (q : ℝ) / Real.log 2)) :=
  c62_sing_diag_shannon_sum_le_gen n q hq Z hZ blk
    (fun s j => le_trans (hcard s j) (le_of_eq (c62_card_singWeight_eq q s n j))) hsupp

lemma c62_sing_diag_shannon_sum_le_dSum_pairs (n q : ℕ) (hq : 1 ≤ q)
    (Z : Tensor 4 (powDim4 (c61_dSum q) n)) (hZ : Z ≠ 0)
    (blk : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s) → Fin (n + 1))
    (hcard : ∀ (s : Fin 4) (j : Fin (n + 1)),
      (Finset.univ.filter (fun a => blk s a = j)).card ≤
        (Finset.univ.filter (fun x => c62_singWeight q s n x = j)).card)
    (h01 : ∀ y : (t : Fin 4) → Fin (powDim4 (c61_dSum q) n t), Z y ≠ 0 →
      n ≤ (blk 0 (y 0)).1 + (blk 1 (y 1)).1)
    (h23 : ∀ y : (t : Fin 4) → Fin (powDim4 (c61_dSum q) n t), Z y ≠ 0 →
      n ≤ (blk 2 (y 2)).1 + (blk 3 (y 3)).1) :
    ∑ s : Fin 4, (- ∑ a : (t : ({s} : Finset (Fin 4))) → Fin (powDim4 (c61_dSum q) n t.1),
        (reducedDensityMatrix Z {s} a a).re *
          Real.log ((reducedDensityMatrix Z {s} a a).re)) / Real.log 2 ≤
      4 * (Real.log ((n : ℝ) + 1) / Real.log 2) +
        (n : ℝ) * (4 + 2 * (Real.log (q : ℝ) / Real.log 2)) := by
  have h := c62_sing_diag_shannon_sum_le_dSum n q hq Z hZ blk hcard
    (fun y hy => by have h₁ := h01 y hy; have h₂ := h23 y hy; omega)
  rw [Nat.cast_add, Nat.cast_one] at h
  exact h

lemma c62_le_singWeight_add (q n : ℕ) (s₀ s₁ : Fin 4)
    (x₀ : Fin (powDim4 (c61_dSum q) n s₀))
    (x₁ : Fin (powDim4 (c61_dSum q) n s₁))
    (h : ∀ j : Fin n,
      c61_isSing q s₀ (c41_powIdxEquiv (c61_dSum q) n s₀ x₀ j) = true ∨
      c61_isSing q s₁ (c41_powIdxEquiv (c61_dSum q) n s₁ x₁ j) = true) :
    n ≤ (c62_singWeight q s₀ n x₀).1 + (c62_singWeight q s₁ n x₁).1 := by
  let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n =>
    c61_isSing q s₀ (c41_powIdxEquiv (c61_dSum q) n s₀ x₀ j) = true)
  let B : Finset (Fin n) := Finset.univ.filter (fun j : Fin n =>
    c61_isSing q s₁ (c41_powIdxEquiv (c61_dSum q) n s₁ x₁ j) = true)
  have hunion : A ∪ B = Finset.univ := by
    ext j
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact h j
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ A.card + B.card := by
    rw [← hunion]
    exact Finset.card_union_le A B
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

lemma c62_card_pair_isSing_ne (q : ℕ) (i j : Fin 4) :
    (Finset.univ.filter (fun p : Fin (c61_dSum q i) × Fin (c61_dSum q j) =>
      c61_isSing q i p.1 ≠ c61_isSing q j p.2)).card = 2 * q := by
  let A₁ : Finset (Fin (c61_dSum q i)) := Finset.univ.filter (fun a => c61_isSing q i a = true)
  let A₀ : Finset (Fin (c61_dSum q i)) := Finset.univ.filter (fun a => c61_isSing q i a = false)
  let B₁ : Finset (Fin (c61_dSum q j)) := Finset.univ.filter (fun b => c61_isSing q j b = true)
  let B₀ : Finset (Fin (c61_dSum q j)) := Finset.univ.filter (fun b => c61_isSing q j b = false)
  have hset : Finset.univ.filter (fun p : Fin (c61_dSum q i) × Fin (c61_dSum q j) =>
      c61_isSing q i p.1 ≠ c61_isSing q j p.2) = (A₁ ×ˢ B₀) ∪ (A₀ ×ˢ B₁) := by
    ext ⟨a, b⟩
    simp only [A₁, A₀, B₁, B₀, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_product]
    cases c61_isSing q i a <;> cases c61_isSing q j b <;> decide
  have hdisj : Disjoint (A₁ ×ˢ B₀) (A₀ ×ˢ B₁) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [A₁, A₀, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact absurd (h1.1.symm.trans h2.1) (by decide)
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  simp only [A₁, A₀, B₁, B₀, c61_card_isSing_true, c61_card_isSing_false]
  omega

lemma c63_card_pow_pair_isSing_ne (q n : ℕ) (i j : Fin 4) :
    (Finset.univ.filter (fun p : Fin (powDim4 (c61_dSum q) n i) × Fin (powDim4 (c61_dSum q) n j) =>
      ∀ r : Fin n,
        c61_isSing q i (c41_powIdxEquiv (c61_dSum q) n i p.1 r) ≠
        c61_isSing q j (c41_powIdxEquiv (c61_dSum q) n j p.2 r))).card = (2 * q) ^ n := by
  let P : Finset (Fin (c61_dSum q i) × Fin (c61_dSum q j)) :=
    Finset.univ.filter (fun p => c61_isSing q i p.1 ≠ c61_isSing q j p.2)
  have hbij :
      (Finset.univ.filter (fun p : Fin (powDim4 (c61_dSum q) n i) × Fin (powDim4 (c61_dSum q) n j) =>
        ∀ r : Fin n,
          c61_isSing q i (c41_powIdxEquiv (c61_dSum q) n i p.1 r) ≠
          c61_isSing q j (c41_powIdxEquiv (c61_dSum q) n j p.2 r))).card =
      (Fintype.piFinset (fun _ : Fin n => P)).card := by
    refine Finset.card_bij
      (fun p _ r => (c41_powIdxEquiv (c61_dSum q) n i p.1 r, c41_powIdxEquiv (c61_dSum q) n j p.2 r))
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      ext1
      · exact (c41_powIdxEquiv (c61_dSum q) n i).injective
          (funext fun r => congrArg Prod.fst (congrFun h r))
      · exact (c41_powIdxEquiv (c61_dSum q) n j).injective
          (funext fun r => congrArg Prod.snd (congrFun h r))
    · intro f hf
      refine ⟨((c41_powIdxEquiv (c61_dSum q) n i).symm (fun r => (f r).1),
               (c41_powIdxEquiv (c61_dSum q) n j).symm (fun r => (f r).2)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P] at hf ⊢
        intro r
        simp only [Equiv.apply_symm_apply]
        exact hf r
      · funext r
        simp only [Equiv.apply_symm_apply]
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact congrArg (· ^ n) (c62_card_pair_isSing_ne q i j)

def c63_D02q_D13q (q : ℕ) : Tensor 4 (c61_dSum q) :=
  directSum (D02q q) (D13q q)

lemma c63_D02q_D13q_ne_zero (q : ℕ) (hq : 1 ≤ q) : c63_D02q_D13q q ≠ 0 :=
  c40_directSum_ne_zero (D02q q) (D13q q) (c60_D02_ne_zero q hq)

lemma c63_D02q_D13q_ne_zero_isSing (q : ℕ) (x : (s : Fin 4) → Fin (c61_dSum q s))
    (hx : c63_D02q_D13q q x ≠ 0) :
    (c61_isSing q 0 (x 0) ≠ c61_isSing q 1 (x 1)) ∧
    (c61_isSing q 1 (x 1) ≠ c61_isSing q 2 (x 2)) ∧
    (c61_isSing q 2 (x 2) ≠ c61_isSing q 3 (x 3)) ∧
    (c61_isSing q 3 (x 3) ≠ c61_isSing q 0 (x 0)) := by
  unfold c63_D02q_D13q directSum at hx
  by_cases h1 : ∀ s : Fin 4, (x s).1 < dimD02q q s
  · have h0 : (x 0).1 < q := h1 0
    have h1' : (x 1).1 < 1 := h1 1
    have h2 : (x 2).1 < q := h1 2
    have h3 : (x 3).1 < 1 := h1 3
    have b0 : c61_isSing q 0 (x 0) = false := by
      simp only [c61_isSing, decide_eq_false_iff_not]; omega
    have b1 : c61_isSing q 1 (x 1) = true := by
      simp only [c61_isSing, decide_eq_true_eq]; omega
    have b2 : c61_isSing q 2 (x 2) = false := by
      simp only [c61_isSing, decide_eq_false_iff_not]; omega
    have b3 : c61_isSing q 3 (x 3) = true := by
      simp only [c61_isSing, decide_eq_true_eq]; omega
    simp only [b0, b1, b2, b3, ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, and_self]
  · by_cases h2 : ∀ s : Fin 4, dimD02q q s ≤ (x s).1
    · have h0 : q ≤ (x 0).1 := h2 0
      have h0u : (x 0).1 < q + 1 := (x 0).2
      have h1' : 1 ≤ (x 1).1 := h2 1
      have h2' : q ≤ (x 2).1 := h2 2
      have h2u : (x 2).1 < q + 1 := (x 2).2
      have h3 : 1 ≤ (x 3).1 := h2 3
      have b0 : c61_isSing q 0 (x 0) = true := by
        simp only [c61_isSing, decide_eq_true_eq]; omega
      have b1 : c61_isSing q 1 (x 1) = false := by
        simp only [c61_isSing, decide_eq_false_iff_not]; omega
      have b2 : c61_isSing q 2 (x 2) = true := by
        simp only [c61_isSing, decide_eq_true_eq]; omega
      have b3 : c61_isSing q 3 (x 3) = false := by
        simp only [c61_isSing, decide_eq_false_iff_not]; omega
      simp only [b0, b1, b2, b3, ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, and_self]
    · simp only [h1, ↓reduceDIte, h2, ne_eq, not_true_eq_false] at hx

lemma c63_D02q_D13q_pow_ne_zero_isSing_ne (q n : ℕ)
    (x : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s))
    (hx : tensorPow4 (c63_D02q_D13q q) n x ≠ 0) (r : Fin n) :
    (c61_isSing q 0 (c41_powIdxEquiv (c61_dSum q) n 0 (x 0) r) ≠
      c61_isSing q 1 (c41_powIdxEquiv (c61_dSum q) n 1 (x 1) r)) ∧
    (c61_isSing q 1 (c41_powIdxEquiv (c61_dSum q) n 1 (x 1) r) ≠
      c61_isSing q 2 (c41_powIdxEquiv (c61_dSum q) n 2 (x 2) r)) ∧
    (c61_isSing q 2 (c41_powIdxEquiv (c61_dSum q) n 2 (x 2) r) ≠
      c61_isSing q 3 (c41_powIdxEquiv (c61_dSum q) n 3 (x 3) r)) ∧
    (c61_isSing q 3 (c41_powIdxEquiv (c61_dSum q) n 3 (x 3) r) ≠
      c61_isSing q 0 (c41_powIdxEquiv (c61_dSum q) n 0 (x 0) r)) := by
  rw [c41_tensorPow_apply] at hx
  have hr : c63_D02q_D13q q (fun s => c41_powIdxEquiv (c61_dSum q) n s (x s) r) ≠ 0 := by
    intro h0
    exact hx (Finset.prod_eq_zero (Finset.mem_univ r) h0)
  exact c63_D02q_D13q_ne_zero_isSing q _ hr

lemma c63_flag_contract_vanish_01 (q n : ℕ)
    (B : (s : Fin 4) → Matrix (Fin (powDim4 (c61_dSum q) n s)) (Fin (powDim4 (c61_dSum q) n s)) ℂ)
    (blk : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s) → Fin (n + 1))
    (hvan : ∀ (s : Fin 4) (y x : Fin (powDim4 (c61_dSum q) n s)),
      (blk s y).1 < (c62_singWeight q s n x).1 → B s y x = 0)
    (y : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s))
    (hy : (blk 0 (y 0)).1 + (blk 1 (y 1)).1 < n) :
    localFilterAct B (tensorPow4 (c63_D02q_D13q q) n) y = 0 := by
  unfold localFilterAct
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : tensorPow4 (c63_D02q_D13q q) n x = 0
  · simp only [hx, mul_zero]
  · have hne := c63_D02q_D13q_pow_ne_zero_isSing_ne q n x hx
    have h01 : ∀ j : Fin n,
        c61_isSing q 0 (c41_powIdxEquiv (c61_dSum q) n 0 (x 0) j) = true ∨
        c61_isSing q 1 (c41_powIdxEquiv (c61_dSum q) n 1 (x 1) j) = true := by
      intro j
      have h := (hne j).1
      cases h0 : c61_isSing q 0 (c41_powIdxEquiv (c61_dSum q) n 0 (x 0) j) <;>
        cases h1 : c61_isSing q 1 (c41_powIdxEquiv (c61_dSum q) n 1 (x 1) j) <;>
        simp_all
    have hw := c62_le_singWeight_add q n 0 1 (x 0) (x 1) h01
    have hprod : (∏ s : Fin 4, B s (y s) (x s)) = 0 := by
      by_cases hlt0 : (blk 0 (y 0)).1 < (c62_singWeight q 0 n (x 0)).1
      · exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) (hvan 0 (y 0) (x 0) hlt0)
      · have hlt1 : (blk 1 (y 1)).1 < (c62_singWeight q 1 n (x 1)).1 := by omega
        exact Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 4)) (hvan 1 (y 1) (x 1) hlt1)
    simp only [hprod, zero_mul]

lemma c63_flag_contract_vanish_23 (q n : ℕ)
    (B : (s : Fin 4) → Matrix (Fin (powDim4 (c61_dSum q) n s)) (Fin (powDim4 (c61_dSum q) n s)) ℂ)
    (blk : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s) → Fin (n + 1))
    (hvan : ∀ (s : Fin 4) (y x : Fin (powDim4 (c61_dSum q) n s)),
      (blk s y).1 < (c62_singWeight q s n x).1 → B s y x = 0)
    (y : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s))
    (hy : (blk 2 (y 2)).1 + (blk 3 (y 3)).1 < n) :
    localFilterAct B (tensorPow4 (c63_D02q_D13q q) n) y = 0 := by
  unfold localFilterAct
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : tensorPow4 (c63_D02q_D13q q) n x = 0
  · simp only [hx, mul_zero]
  · have hne := c63_D02q_D13q_pow_ne_zero_isSing_ne q n x hx
    have h23 : ∀ j : Fin n,
        c61_isSing q 2 (c41_powIdxEquiv (c61_dSum q) n 2 (x 2) j) = true ∨
        c61_isSing q 3 (c41_powIdxEquiv (c61_dSum q) n 3 (x 3) j) = true := by
      intro j
      have h := (hne j).2.2.1
      cases h2 : c61_isSing q 2 (c41_powIdxEquiv (c61_dSum q) n 2 (x 2) j) <;>
        cases h3 : c61_isSing q 3 (c41_powIdxEquiv (c61_dSum q) n 3 (x 3) j) <;>
        simp_all
    have hw := c62_le_singWeight_add q n 2 3 (x 2) (x 3) h23
    have hprod : (∏ s : Fin 4, B s (y s) (x s)) = 0 := by
      by_cases hlt2 : (blk 2 (y 2)).1 < (c62_singWeight q 2 n (x 2)).1
      · exact Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 4)) (hvan 2 (y 2) (x 2) hlt2)
      · have hlt3 : (blk 3 (y 3)).1 < (c62_singWeight q 3 n (x 3)).1 := by omega
        exact Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 4)) (hvan 3 (y 3) (x 3) hlt3)
    simp only [hprod, zero_mul]

lemma c63_sing_cutEntropy_sum_le_dSum_pairs (n q : ℕ) (hq : 1 ≤ q)
    (Z : Tensor 4 (powDim4 (c61_dSum q) n)) (hZ : Z ≠ 0)
    (blk : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s) → Fin (n + 1))
    (hcard : ∀ (s : Fin 4) (j : Fin (n + 1)),
      (Finset.univ.filter (fun a => blk s a = j)).card ≤
        (Finset.univ.filter (fun x => c62_singWeight q s n x = j)).card)
    (h01 : ∀ y : (t : Fin 4) → Fin (powDim4 (c61_dSum q) n t),
      Z y ≠ 0 → n ≤ (blk 0 (y 0)).1 + (blk 1 (y 1)).1)
    (h23 : ∀ y : (t : Fin 4) → Fin (powDim4 (c61_dSum q) n t),
      Z y ≠ 0 → n ≤ (blk 2 (y 2)).1 + (blk 3 (y 3)).1) :
    (∑ s : Fin 4, cutEntropy Z {s}) ≤
      4 * (Real.log ((n : ℝ) + 1) / Real.log 2) + (n : ℝ) * (4 + 2 * (Real.log (q : ℝ) / Real.log 2)) := by
  have hle : ∀ s : Fin 4,
      cutEntropy Z {s} ≤
        (-∑ a : (t : ({s} : Finset (Fin 4))) → Fin (powDim4 (c61_dSum q) n t.1),
          (reducedDensityMatrix Z {s} a a).re * Real.log ((reducedDensityMatrix Z {s} a a).re)) / Real.log 2 := by
    intro s
    rw [c4_cutEntropy_eq_rdm_entropy]
    have hstep := c56_hermitian_entropy_le_diag_shannon
      (reducedDensityMatrix Z {s}) 1 (reducedDensityMatrix_isHermitian Z {s})
      (c3_reducedDensityMatrix_eigenvalues_nonneg Z {s})
      (by simp) (by simp)
    simp only [Matrix.conjTranspose_one, one_mul, mul_one] at hstep
    calc -(∑ i, (reducedDensityMatrix_isHermitian Z {s}).eigenvalues i *
            Real.log ((reducedDensityMatrix_isHermitian Z {s}).eigenvalues i) / Real.log 2)
        ≤ -(∑ b, (reducedDensityMatrix Z {s} b b).re *
            Real.log ((reducedDensityMatrix Z {s} b b).re) / Real.log 2) := hstep
      _ = (-∑ b, (reducedDensityMatrix Z {s} b b).re *
            Real.log ((reducedDensityMatrix Z {s} b b).re)) / Real.log 2 := by
          rw [← Finset.sum_div, neg_div]
  exact (Finset.sum_le_sum (fun s _ => hle s)).trans
    (c62_sing_diag_shannon_sum_le_dSum_pairs n q hq Z hZ blk hcard h01 h23)

lemma c63_flag_sing_cutEntropy_sum_le (q n : ℕ) (hq : 1 ≤ q)
    (B : (s : Fin 4) → Matrix (Fin (powDim4 (c61_dSum q) n s)) (Fin (powDim4 (c61_dSum q) n s)) ℂ)
    (hZ : localFilterAct B (tensorPow4 (c63_D02q_D13q q) n) ≠ 0)
    (blk : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s) → Fin (n + 1))
    (hcard : ∀ (s : Fin 4) (j : Fin (n + 1)),
      (Finset.univ.filter (fun a => blk s a = j)).card ≤
        (Finset.univ.filter (fun x => c62_singWeight q s n x = j)).card)
    (hvan : ∀ (s : Fin 4) (y x : Fin (powDim4 (c61_dSum q) n s)),
      (blk s y).1 < (c62_singWeight q s n x).1 → B s y x = 0) :
    (∑ s : Fin 4, cutEntropy (localFilterAct B (tensorPow4 (c63_D02q_D13q q) n)) {s}) ≤
      4 * (Real.log ((n : ℝ) + 1) / Real.log 2) + (n : ℝ) * (4 + 2 * (Real.log (q : ℝ) / Real.log 2)) := by
  refine c63_sing_cutEntropy_sum_le_dSum_pairs n q hq
    (localFilterAct B (tensorPow4 (c63_D02q_D13q q) n)) hZ blk hcard ?_ ?_
  · intro y hy
    by_contra hlt
    exact hy (c63_flag_contract_vanish_01 q n B blk hvan y (by omega))
  · intro y hy
    by_contra hlt
    exact hy (c63_flag_contract_vanish_23 q n B blk hvan y (by omega))

lemma c63_D02q_D13q_pow_ne_zero (q n : ℕ) (hq : 1 ≤ q) :
    tensorPow4 (c63_D02q_D13q q) n ≠ 0 := by
  have ⟨y, hy⟩ : ∃ y, c63_D02q_D13q q y ≠ 0 := by
    by_contra h
    exact c63_D02q_D13q_ne_zero q hq (funext fun y => by by_contra hy; exact h ⟨y, hy⟩)
  intro h0
  let x : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s) :=
    fun s => (c41_powIdxEquiv (c61_dSum q) n s).symm (fun _ => y s)
  have hx : tensorPow4 (c63_D02q_D13q q) n x = 0 := congrFun h0 x
  rw [c41_tensorPow_apply] at hx
  simp only [x, Equiv.apply_symm_apply] at hx
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hx
  exact pow_ne_zero n hy hx

lemma c63_D02q_D13q_pow_supp_01 (q n : ℕ)
    (x : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s))
    (hx : tensorPow4 (c63_D02q_D13q q) n x ≠ 0) :
    (x 0, x 1) ∈ Finset.univ.filter
      (fun p : Fin (powDim4 (c61_dSum q) n 0) × Fin (powDim4 (c61_dSum q) n 1) =>
        ∀ r : Fin n,
          c61_isSing q 0 (c41_powIdxEquiv (c61_dSum q) n 0 p.1 r) ≠
          c61_isSing q 1 (c41_powIdxEquiv (c61_dSum q) n 1 p.2 r)) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro r
  exact (c63_D02q_D13q_pow_ne_zero_isSing_ne q n x hx r).1

lemma c63_D02q_D13q_pow_supp_12 (q n : ℕ)
    (x : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s))
    (hx : tensorPow4 (c63_D02q_D13q q) n x ≠ 0) :
    (x 1, x 2) ∈ Finset.univ.filter
      (fun p : Fin (powDim4 (c61_dSum q) n 1) × Fin (powDim4 (c61_dSum q) n 2) =>
        ∀ r : Fin n,
          c61_isSing q 1 (c41_powIdxEquiv (c61_dSum q) n 1 p.1 r) ≠
          c61_isSing q 2 (c41_powIdxEquiv (c61_dSum q) n 2 p.2 r)) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro r
  exact (c63_D02q_D13q_pow_ne_zero_isSing_ne q n x hx r).2.1

lemma c63_D02q_D13q_pair_le_add_four (q n : ℕ) (hq : 1 ≤ q)
    (A : (s : Fin 4) →
      Matrix (Fin (powDim4 (c61_dSum q) n s)) (Fin (powDim4 (c61_dSum q) n s)) ℂ)
    (hA : localInvertible A) :
    cutEntropy (localFilterAct A (tensorPow4 (c63_D02q_D13q q) n)) ({0, 1} : Finset (Fin 4)) +
      cutEntropy (localFilterAct A (tensorPow4 (c63_D02q_D13q q) n)) ({1, 2} : Finset (Fin 4)) ≤
      (n : ℝ) * (2 + 2 * (Real.log (q : ℝ) / Real.log 2)) + 4 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  let x : ℝ := (n : ℝ) * (1 + Real.log (q : ℝ) / Real.log 2) / 2
  have hx_nn : 0 ≤ x := by
    dsimp only [x]
    positivity
  let N : ℕ := Nat.ceil x
  have hpow_nat : (2 * q) ^ n ≤ 4 ^ N := by
    have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by linarith
    have hpow_pos : (0 : ℝ) < (2 * (q : ℝ)) ^ n := pow_pos h2q_pos n
    have h4N_pos : (0 : ℝ) < (4 : ℝ) ^ N := pow_pos (by norm_num) N
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      ring
    have hlog2q : Real.log (2 * (q : ℝ)) = Real.log 2 + Real.log (q : ℝ) :=
      Real.log_mul (by norm_num) (by linarith)
    have hlog_le : Real.log ((2 * (q : ℝ)) ^ n) ≤ Real.log ((4 : ℝ) ^ N) := by
      rw [Real.log_pow, Real.log_pow, hlog2q, hlog4]
      have hle : x ≤ (N : ℝ) := Nat.le_ceil x
      have h2x : (n : ℝ) * (1 + Real.log (q : ℝ) / Real.log 2) ≤ 2 * (N : ℝ) := by
        dsimp only [x] at hle
        linarith
      have hmul := mul_le_mul_of_nonneg_right h2x (le_of_lt hlog2_pos)
      have hlhs : (n : ℝ) * (1 + Real.log (q : ℝ) / Real.log 2) * Real.log 2 =
          (n : ℝ) * (Real.log 2 + Real.log (q : ℝ)) := by
        rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hlog2_ne]
      have hrhs2 : 2 * (N : ℝ) * Real.log 2 = (N : ℝ) * (2 * Real.log 2) := by ring
      linarith
    have hpow_real : (2 * (q : ℝ)) ^ n ≤ (4 : ℝ) ^ N := by
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log hpow_pos, Real.exp_log h4N_pos] at hexp
      exact hexp
    have hcast : (((2 * q) ^ n : ℕ) : ℝ) ≤ ((4 ^ N : ℕ) : ℝ) := by
      push_cast
      exact hpow_real
    exact Nat.cast_le.mp hcast
  have h01 := c59_pair_cut_le (i := (0 : Fin 4)) (j := (1 : Fin 4)) (by decide)
    (tensorPow4 (c63_D02q_D13q q) n) A hA
    (Finset.univ.filter (fun p :
      Fin (powDim4 (c61_dSum q) n 0) × Fin (powDim4 (c61_dSum q) n 1) =>
      ∀ r : Fin n,
        c61_isSing q 0 (c41_powIdxEquiv (c61_dSum q) n 0 p.1 r) ≠
        c61_isSing q 1 (c41_powIdxEquiv (c61_dSum q) n 1 p.2 r)))
    N ((le_of_eq (c63_card_pow_pair_isSing_ne q n 0 1)).trans hpow_nat)
    (c63_D02q_D13q_pow_supp_01 q n)
  have h12 := c59_pair_cut_le (i := (1 : Fin 4)) (j := (2 : Fin 4)) (by decide)
    (tensorPow4 (c63_D02q_D13q q) n) A hA
    (Finset.univ.filter (fun p :
      Fin (powDim4 (c61_dSum q) n 1) × Fin (powDim4 (c61_dSum q) n 2) =>
      ∀ r : Fin n,
        c61_isSing q 1 (c41_powIdxEquiv (c61_dSum q) n 1 p.1 r) ≠
        c61_isSing q 2 (c41_powIdxEquiv (c61_dSum q) n 2 p.2 r)))
    N ((le_of_eq (c63_card_pow_pair_isSing_ne q n 1 2)).trans hpow_nat)
    (c63_D02q_D13q_pow_supp_12 q n)
  have hN_lt : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nn
  have h4x : 4 * x = (n : ℝ) * (2 + 2 * (Real.log (q : ℝ) / Real.log 2)) := by
    dsimp only [x]
    ring
  linarith

lemma c63_flag_crofton_sum_le_all_q (q n : ℕ) (hq : 1 ≤ q)
    (B : (s : Fin 4) →
      Matrix (Fin (powDim4 (c61_dSum q) n s)) (Fin (powDim4 (c61_dSum q) n s)) ℂ)
    (hB : localInvertible B)
    (hZ : localFilterAct B (tensorPow4 (c63_D02q_D13q q) n) ≠ 0)
    (blk : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s) → Fin (n + 1))
    (hcard : ∀ (s : Fin 4) (j : Fin (n + 1)),
      (Finset.univ.filter (fun a => blk s a = j)).card ≤
        (Finset.univ.filter (fun x => c62_singWeight q s n x = j)).card)
    (hvan : ∀ (s : Fin 4) (y x : Fin (powDim4 (c61_dSum q) n s)),
      (blk s y).1 < (c62_singWeight q s n x).1 → B s y x = 0) :
    (1 - Real.sqrt 2 / 2) *
        (∑ s : Fin 4, cutEntropy (localFilterAct B (tensorPow4 (c63_D02q_D13q q) n)) {s}) +
      (Real.sqrt 2 - 1) *
        (cutEntropy (localFilterAct B (tensorPow4 (c63_D02q_D13q q) n)) ({0, 1} : Finset (Fin 4)) +
         cutEntropy (localFilterAct B (tensorPow4 (c63_D02q_D13q q) n)) ({1, 2} : Finset (Fin 4))) ≤
      (n : ℝ) * (2 + Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2)) +
        4 * (1 - Real.sqrt 2 / 2) * (Real.log ((n : ℝ) + 1) / Real.log 2) +
        4 * (Real.sqrt 2 - 1) := by
  have hsing := c63_flag_sing_cutEntropy_sum_le q n hq B hZ blk hcard hvan
  have hpair := c63_D02q_D13q_pair_le_add_four q n hq B hB
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hw1 : 0 ≤ 1 - Real.sqrt 2 / 2 := by nlinarith
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by nlinarith
  have hm1 := mul_le_mul_of_nonneg_left hsing hw1
  have hm2 := mul_le_mul_of_nonneg_left hpair hw2
  have hident :
      (1 - Real.sqrt 2 / 2) *
          (4 * (Real.log ((n : ℝ) + 1) / Real.log 2) +
            (n : ℝ) * (4 + 2 * (Real.log (q : ℝ) / Real.log 2))) +
        (Real.sqrt 2 - 1) *
          ((n : ℝ) * (2 + 2 * (Real.log (q : ℝ) / Real.log 2)) + 4) =
        (n : ℝ) * (2 + Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2)) +
          4 * (1 - Real.sqrt 2 / 2) * (Real.log ((n : ℝ) + 1) / Real.log 2) +
          4 * (Real.sqrt 2 - 1) := by ring
  linarith

lemma c64_D02q_D13q_eq_directSum (q : ℕ) :
    c63_D02q_D13q q = directSum (D02q q) (D13q q) := by
  ext x
  simp [c63_D02q_D13q, directSum, D02q, D13q, dimD02q, dimD13q]

lemma c64_isUnit_det_of_localInvertible {dim : Fin 4 → ℕ}
    (A : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hA : localInvertible A) (s : Fin 4) : IsUnit (A s).det := by
  obtain ⟨u, hu⟩ := hA s
  have hmul : (A s).det * (↑u⁻¹ : Matrix (Fin (dim s)) (Fin (dim s)) ℂ).det = 1 := by
    rw [← Matrix.det_mul, ← hu, u.mul_inv, Matrix.det_one]
  exact ⟨⟨(A s).det, (↑u⁻¹ : Matrix (Fin (dim s)) (Fin (dim s)) ℂ).det, hmul,
    by rw [mul_comm]; exact hmul⟩, rfl⟩

lemma c64_mulVec_eq_zero_of_isUnit_det {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (hM : IsUnit M.det) (v : α → ℂ) (hv : M.mulVec v = 0) : v = 0 := by
  have h1 : (M.adjugate * M).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul] at h1
  ext i
  have h2 := congr_fun h1 i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Pi.zero_apply] at h2
  exact (mul_eq_zero.mp h2).resolve_left hM.ne_zero

lemma c64_subblock_equiv_and_inv {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (hM : IsUnit M.det) (S T : Finset α)
    (hTcard : T.card ≤ S.card) (hvan : ∀ y ∉ T, ∀ x ∈ S, M y x = 0) :
    ∃ e : {x : α // x ∉ S} ≃ {y : α // y ∉ T},
      IsUnit (Matrix.of (fun y z : {y : α // y ∉ T} => M y.1 (e.symm z).1)).det := by
  let φ : (↥S → ℂ) →ₗ[ℂ] (↥T → ℂ) :=
    { toFun := fun u y => ∑ x : ↥S, M y.1 x.1 * u x
      map_add' := fun u v => by
        ext y
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => by ring) }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    let u' : α → ℂ := fun x => if hx : x ∈ S then u ⟨x, hx⟩ else 0
    have hMu' : M.mulVec u' = 0 := by
      ext y
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases hy : y ∈ T
      · have hsum : ∑ x : α, M y x * u' x = ∑ x : ↥S, M y x.1 * u x := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [← Finset.sum_coe_sort S (fun x => M y x * u' x)]
            exact Finset.sum_congr rfl (fun x _ => by simp only [u', x.2, ↓reduceDIte])
          · intro x _ hx; simp only [u', hx, ↓reduceDIte, mul_zero]
        rw [hsum]
        exact congr_fun hu ⟨y, hy⟩
      · refine Finset.sum_eq_zero (fun x _ => ?_)
        by_cases hx : x ∈ S
        · simp only [hvan y hy x hx, zero_mul]
        · simp only [u', hx, ↓reduceDIte, mul_zero]
    have hu'0 := c64_mulVec_eq_zero_of_isUnit_det M hM u' hMu'
    ext x
    have := congr_fun hu'0 x.1
    simpa only [u', x.2, ↓reduceDIte, Pi.zero_apply] using this
  have hST : S.card ≤ T.card := by
    have hle := LinearMap.finrank_le_finrank_of_injective hφ_inj
    simpa only [Module.finrank_pi, Fintype.card_coe] using hle
  have hcard_eq : T.card = S.card := le_antisymm hTcard hST
  have hcard_compl : Fintype.card {x : α // x ∉ S} = Fintype.card {y : α // y ∉ T} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard_eq]
  let e : {x : α // x ∉ S} ≃ {y : α // y ∉ T} := Fintype.equivOfCardEq hcard_compl
  refine ⟨e, ?_⟩
  let B : Matrix {y : α // y ∉ T} {y : α // y ∉ T} ℂ :=
    Matrix.of (fun y z => M y.1 (e.symm z).1)
  have hinj : Function.Injective B.transpose.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let v' : α → ℂ := fun y => if hy : y ∉ T then v ⟨y, hy⟩ else 0
    have hv' : ∀ y : {y : α // y ∉ T}, v' y.1 = v y := fun y => by
      have _hy : y.1 ∉ T := y.2
      dsimp only [v']
      split
      · rfl
      · contradiction
    have hMv' : M.transpose.mulVec v' = 0 := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      by_cases hx : x ∈ S
      · refine Finset.sum_eq_zero (fun y _ => ?_)
        by_cases hy : y ∉ T
        · simp only [hvan y hy x hx, zero_mul]
        · simp only [v', hy, ↓reduceDIte, mul_zero]
      · have hsplit := Fintype.sum_subtype_add_sum_subtype (fun y : α => y ∉ T)
          (fun y => M y x * v' y)
        rw [← hsplit]
        have h2 : ∀ y : {y : α // ¬y ∉ T}, M y.1 x * v' y.1 = 0 :=
          fun y => by simp only [v', y.2, ↓reduceDIte, mul_zero]
        simp_rw [h2]
        rw [Finset.sum_const_zero, add_zero]
        have h1 : ∑ y : {y : α // y ∉ T}, M y.1 x * v' y.1 =
            (B.transpose.mulVecLin v) (e ⟨x, hx⟩) := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            B, Matrix.of_apply, Equiv.symm_apply_apply]
          exact Finset.sum_congr rfl (fun y _ => by rw [hv' y])
        rw [h1, hv, Pi.zero_apply]
    have hM' : IsUnit M.transpose.det := by rw [Matrix.det_transpose]; exact hM
    have hv'0 := c64_mulVec_eq_zero_of_isUnit_det M.transpose hM' v' hMv'
    ext y
    have hvy := congr_fun hv'0 y.1
    rw [hv' y] at hvy
    exact hvy
  have hsurj : Function.Surjective B.transpose.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  let e_vec : {y : α // y ∉ T} → ({y : α // y ∉ T} → ℂ) :=
    fun j i => if i = j then 1 else 0
  let C : Matrix {y : α // y ∉ T} {y : α // y ∉ T} ℂ :=
    Matrix.of (fun i j => Classical.choose (hsurj (e_vec j)) i)
  have hBC : B.transpose * C = 1 := by
    ext i j
    have h1 : B.transpose.mulVecLin (Classical.choose (hsurj (e_vec j))) i = e_vec j i :=
      congr_fun (Classical.choose_spec (hsurj (e_vec j))) i
    simpa only [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      C, Matrix.of_apply, e_vec, Matrix.one_apply] using h1
  have hdet : B.det * C.det = 1 := by
    rw [← Matrix.det_transpose B, ← Matrix.det_mul, hBC, Matrix.det_one]
  exact ⟨⟨B.det, C.det, hdet, by rw [mul_comm]; exact hdet⟩, rfl⟩

lemma c64_flag_unitary_exists :
    ∀ (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
      (w : α → Fin (m + 1)) (A : Matrix α α ℂ), IsUnit A.det →
      ∃ (V : Matrix α α ℂ) (blk : α → Fin (m + 1)),
        V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1 ∧
        (∀ j : Fin (m + 1),
          (Finset.univ.filter (fun a => blk a = j)).card ≤
            (Finset.univ.filter (fun x => w x = j)).card) ∧
        (∀ y x : α, (blk y).1 < (w x).1 → (V.conjTranspose * A) y x = 0)
  | 0, α, _, _, w, A, _ => by
      refine ⟨1, w, by simp, by simp, fun _ => le_rfl, fun y x h => ?_⟩
      omega
  | m + 1, α, _, _, w, A, hA => by
      let S : Finset α := Finset.univ.filter (fun x => (w x).1 = m + 1)
      obtain ⟨V₁, T, hV₁l, hV₁r, hTcard, hV₁van⟩ := c57_subspace_unitary_exists A hA S
      let M : Matrix α α ℂ := V₁.conjTranspose * A
      have hV₁det : IsUnit V₁.conjTranspose.det := by
        have hmul : V₁.conjTranspose.det * V₁.det = 1 := by
          rw [← Matrix.det_mul, hV₁l, Matrix.det_one]
        exact ⟨⟨V₁.conjTranspose.det, V₁.det, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
      have hM : IsUnit M.det := by rw [Matrix.det_mul]; exact hV₁det.mul hA
      obtain ⟨e, hB⟩ := c64_subblock_equiv_and_inv M hM S T hTcard hV₁van
      let B : Matrix {y : α // y ∉ T} {y : α // y ∉ T} ℂ :=
        Matrix.of (fun y z => M y.1 (e.symm z).1)
      let w' : {y : α // y ∉ T} → Fin (m + 1) := fun z =>
        ⟨(w (e.symm z).1).1, by
          have hz := (e.symm z).2
          have hne : (w (e.symm z).1).1 ≠ m + 1 := by
            intro heq; exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          omega⟩
      obtain ⟨V₂, blk', hV₂l, hV₂r, hcard', hV₂van⟩ := c64_flag_unitary_exists m w' B hB
      let W : Matrix α α ℂ := Matrix.of (fun y₁ y₂ =>
        if h₁ : y₁ ∈ T then (if y₁ = y₂ then 1 else 0)
        else if h₂ : y₂ ∈ T then 0
        else V₂ ⟨y₁, h₁⟩ ⟨y₂, h₂⟩)
      have hWl : W.conjTranspose * W = 1 := by
        ext a b
        rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun c : α => c ∈ T)]
        by_cases ha : a ∈ T
        · have h2 : ∑ c : {c : α // ¬c ∈ T}, W.conjTranspose a c.1 * W c.1 b = 0 :=
            Finset.sum_eq_zero (fun c _ => by
              simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, c.2, ha,
                ↓reduceDIte, star_zero, zero_mul])
          rw [h2, add_zero]
          have h1 : ∀ c : {c : α // c ∈ T}, W.conjTranspose a c.1 * W c.1 b =
              if c = ⟨a, ha⟩ then (if a = b then 1 else 0) else 0 := by
            intro c
            simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, c.2, ↓reduceDIte]
            by_cases hca : c.1 = a
            · have hc : c = ⟨a, ha⟩ := Subtype.ext hca
              subst hc
              simp only [↓reduceIte, star_one, one_mul]
            · have hcne : c ≠ ⟨a, ha⟩ := fun h => hca (congr_arg Subtype.val h)
              simp only [hca, hcne, ↓reduceIte, star_zero, zero_mul]
          simp_rw [h1]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
        · have h1 : ∀ c : {c : α // c ∈ T}, W.conjTranspose a c.1 * W c.1 b = 0 := by
            intro c
            have hne : c.1 ≠ a := fun h => ha (h ▸ c.2)
            simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, c.2, hne,
              ↓reduceDIte, ↓reduceIte, star_zero, zero_mul]
          simp_rw [h1]
          rw [Finset.sum_const_zero, zero_add]
          by_cases hb : b ∈ T
          · have hne : a ≠ b := fun h => ha (h ▸ hb)
            rw [Matrix.one_apply_ne hne]
            exact Finset.sum_eq_zero (fun c _ => by
              simp only [W, Matrix.of_apply, c.2, hb, ↓reduceDIte, mul_zero])
          · have h2 := congr_fun (congr_fun hV₂l ⟨a, ha⟩) ⟨b, hb⟩
            rw [Matrix.mul_apply, Matrix.one_apply] at h2
            convert h2 using 1
            · exact Finset.sum_congr rfl (fun c _ => by
                simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, c.2, ha, hb,
                  ↓reduceDIte])
            · simp only [Matrix.one_apply, Subtype.mk.injEq]
      have hWr : W * W.conjTranspose = 1 := by
        ext a b
        rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun c : α => c ∈ T)]
        by_cases ha : a ∈ T
        · have h2 : ∑ c : {c : α // ¬c ∈ T}, W a c.1 * W.conjTranspose c.1 b = 0 :=
            Finset.sum_eq_zero (fun c _ => by
              have hne : a ≠ c.1 := fun h => c.2 (h ▸ ha)
              simp only [W, Matrix.of_apply, ha, hne, ↓reduceDIte, ↓reduceIte, zero_mul])
          rw [h2, add_zero]
          have h1 : ∀ c : {c : α // c ∈ T}, W a c.1 * W.conjTranspose c.1 b =
              if c = ⟨a, ha⟩ then (if a = b then 1 else 0) else 0 := by
            intro c
            simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, ha, ↓reduceDIte]
            by_cases hca : a = c.1
            · have hc : c = ⟨a, ha⟩ := Subtype.ext hca.symm
              subst hc
              by_cases hab : a = b
              · subst hab; simp only [ha, ↓reduceDIte, ↓reduceIte, star_one, mul_one]
              · by_cases hb : b ∈ T
                · have hba : b ≠ a := Ne.symm hab
                  simp only [hb, hab, hba, ↓reduceDIte, ↓reduceIte, star_zero, mul_zero]
                · simp only [hb, hab, ha, ↓reduceDIte, ↓reduceIte, star_zero, mul_zero]
            · have hcne : c ≠ ⟨a, ha⟩ := fun h => hca (congr_arg Subtype.val h).symm
              simp only [hca, hcne, ↓reduceIte, zero_mul]
          simp_rw [h1]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
        · have h1 : ∀ c : {c : α // c ∈ T}, W a c.1 * W.conjTranspose c.1 b = 0 := by
            intro c
            simp only [W, Matrix.of_apply, ha, c.2, ↓reduceDIte, zero_mul]
          simp_rw [h1]
          rw [Finset.sum_const_zero, zero_add]
          by_cases hb : b ∈ T
          · have hne : a ≠ b := fun h => ha (h ▸ hb)
            rw [Matrix.one_apply_ne hne]
            exact Finset.sum_eq_zero (fun c _ => by
              have hbc : b ≠ c.1 := fun h => c.2 (h ▸ hb)
              simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, hb, hbc,
                ↓reduceDIte, ↓reduceIte, star_zero, mul_zero])
          · have h2 := congr_fun (congr_fun hV₂r ⟨a, ha⟩) ⟨b, hb⟩
            rw [Matrix.mul_apply, Matrix.one_apply] at h2
            convert h2 using 1
            · exact Finset.sum_congr rfl (fun c _ => by
                simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, c.2, ha, hb,
                  ↓reduceDIte])
            · simp only [Matrix.one_apply, Subtype.mk.injEq]
      let blk : α → Fin (m + 2) := fun y =>
        if hy : y ∈ T then Fin.last (m + 1) else (blk' ⟨y, hy⟩).castSucc
      refine ⟨V₁ * W, blk, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V₁.conjTranspose,
          hV₁l, Matrix.one_mul, hWl]
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W,
          hWr, Matrix.one_mul, hV₁r]
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · have hflt : Finset.univ.filter (fun a => blk a = Fin.last (m + 1)) = T := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, blk]
            by_cases ha : a ∈ T
            · simp only [ha, ↓reduceDIte]
            · simp only [ha, ↓reduceDIte, Fin.castSucc_ne_last]
          have hS : Finset.univ.filter (fun x => w x = Fin.last (m + 1)) = S := by
            ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
              Fin.val_last]
          rw [hflt, hS]
          exact hTcard
        · intro j'
          have hcard1 : (Finset.univ.filter (fun a => blk a = j'.castSucc)).card =
              (Finset.univ.filter (fun a : {y : α // y ∉ T} => blk' a = j')).card := by
            refine Finset.card_bij
              (fun a ha => ⟨a, by
                have hba := (Finset.mem_filter.mp ha).2
                intro haT
                simp only [blk, haT, ↓reduceDIte] at hba
                exact (Fin.castSucc_ne_last j') hba.symm⟩)
              (fun a ha => ?_) (fun a₁ _ a₂ _ h => congr_arg Subtype.val h) (fun b hb => ?_)
            · have hba := (Finset.mem_filter.mp ha).2
              have haT : a ∉ T := by
                intro h; simp only [blk, h, ↓reduceDIte] at hba
                exact (Fin.castSucc_ne_last j') hba.symm
              simp only [blk, haT, ↓reduceDIte, Fin.castSucc_inj] at hba
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩
            · refine ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
              simp only [blk, b.2, ↓reduceDIte, (Finset.mem_filter.mp hb).2]
          have hcard2 : (Finset.univ.filter (fun z : {y : α // y ∉ T} => w' z = j')).card ≤
              (Finset.univ.filter (fun x : α => w x = j'.castSucc)).card := by
            refine Finset.card_le_card_of_injOn (fun z => (e.symm z).1) ?_ ?_
            · intro z hz
              have hwz : (w' z).1 = j'.1 := congr_arg Fin.val (Finset.mem_filter.mp hz).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hwz⟩
            · intro z₁ _ z₂ _ heq
              exact e.symm.injective (Subtype.ext heq)
          exact (hcard1.le.trans (hcard' j')).trans hcard2
      · intro y x hlt
        have hy : y ∉ T := by
          intro hyT
          simp only [blk, hyT, ↓reduceDIte, Fin.val_last] at hlt
          omega
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        change (W.conjTranspose * M) y x = 0
        rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun c : α => c ∈ T)]
        have h1 : ∀ c : {c : α // c ∈ T}, W.conjTranspose y c.1 * M c.1 x = 0 := by
          intro c
          have hne : c.1 ≠ y := fun h => hy (h ▸ c.2)
          simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, c.2, hne,
            ↓reduceDIte, ↓reduceIte, star_zero, zero_mul]
        simp_rw [h1]
        rw [Finset.sum_const_zero, zero_add]
        by_cases hx : x ∈ S
        · exact Finset.sum_eq_zero (fun c _ => by
            have hMcx : M c.1 x = 0 := hV₁van c.1 c.2 x hx
            rw [hMcx, mul_zero])
        · have hEq : ∑ c : {c : α // ¬c ∈ T}, W.conjTranspose y c.1 * M c.1 x =
              (V₂.conjTranspose * B) ⟨y, hy⟩ (e ⟨x, hx⟩) := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, c.2, hy, ↓reduceDIte,
              B, Equiv.symm_apply_apply]
          rw [hEq]
          apply hV₂van
          have hblky : (blk' ⟨y, hy⟩).1 = (blk y).1 := by
            simp only [blk, hy, ↓reduceDIte, Fin.val_castSucc]
          have hwx : (w' (e ⟨x, hx⟩)).1 = (w x).1 := by
            simp only [w', Equiv.symm_apply_apply]
          omega

lemma c64_exists_flag_unitary_dSum (q n : ℕ)
    (A : (s : Fin 4) → Matrix (Fin (powDim4 (c61_dSum q) n s))
      (Fin (powDim4 (c61_dSum q) n s)) ℂ)
    (hA : localInvertible A) :
    ∃ (U : (s : Fin 4) → Matrix (Fin (powDim4 (c61_dSum q) n s))
        (Fin (powDim4 (c61_dSum q) n s)) ℂ)
      (blk : (s : Fin 4) → Fin (powDim4 (c61_dSum q) n s) → Fin (n + 1)),
      (∀ s, (U s).conjTranspose * U s = 1) ∧
      (∀ s, U s * (U s).conjTranspose = 1) ∧
      (∀ (s : Fin 4) (j : Fin (n + 1)),
        (Finset.univ.filter (fun a => blk s a = j)).card ≤
          (Finset.univ.filter (fun x => c62_singWeight q s n x = j)).card) ∧
      (∀ (s : Fin 4) (y x : Fin (powDim4 (c61_dSum q) n s)),
        (blk s y).1 < (c62_singWeight q s n x).1 →
          ((U s).conjTranspose * A s) y x = 0) := by
  have hex : ∀ s : Fin 4,
      ∃ (V : Matrix (Fin (powDim4 (c61_dSum q) n s)) (Fin (powDim4 (c61_dSum q) n s)) ℂ)
        (b : Fin (powDim4 (c61_dSum q) n s) → Fin (n + 1)),
        V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1 ∧
        (∀ j : Fin (n + 1),
          (Finset.univ.filter (fun a => b a = j)).card ≤
            (Finset.univ.filter (fun x => c62_singWeight q s n x = j)).card) ∧
        (∀ y x, (b y).1 < (c62_singWeight q s n x).1 → (V.conjTranspose * A s) y x = 0) :=
    fun s => c64_flag_unitary_exists n (c62_singWeight q s n) (A s)
      (c64_isUnit_det_of_localInvertible A hA s)
  refine ⟨fun s => Classical.choose (hex s),
    fun s => Classical.choose (Classical.choose_spec (hex s)),
    fun s => (Classical.choose_spec (Classical.choose_spec (hex s))).1,
    fun s => (Classical.choose_spec (Classical.choose_spec (hex s))).2.1,
    fun s => (Classical.choose_spec (Classical.choose_spec (hex s))).2.2.1,
    fun s => (Classical.choose_spec (Classical.choose_spec (hex s))).2.2.2⟩

lemma c64_localFilterAct_mul {dim : Fin 4 → ℕ}
    (U A : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (T : Tensor 4 dim) :
    localFilterAct (fun s => U s * A s) T = localFilterAct U (localFilterAct A T) := by
  ext y
  simp only [localFilterAct, Matrix.mul_apply]
  calc ∑ x, (∏ s, ∑ z, U s (y s) z * A s z (x s)) * T x
      = ∑ x, (∑ z : (s : Fin 4) → Fin (dim s),
          ∏ s, (U s (y s) (z s) * A s (z s) (x s))) * T x := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Fintype.prod_sum]
    _ = ∑ x, ∑ z : (s : Fin 4) → Fin (dim s),
          (∏ s, U s (y s) (z s)) * ((∏ s, A s (z s) (x s)) * T x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [Finset.prod_mul_distrib, mul_assoc]
    _ = ∑ z : (s : Fin 4) → Fin (dim s),
          (∏ s, U s (y s) (z s)) * (∑ x, (∏ s, A s (z s) (x s)) * T x) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun z _ => (Finset.mul_sum _ _ _).symm)

lemma c64_localFilterAct_ne_zero_of_localInvertible {dim : Fin 4 → ℕ}
    (B : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ) (hB : localInvertible B)
    {T : Tensor 4 dim} (hT : T ≠ 0) : localFilterAct B T ≠ 0 := by
  intro h0
  apply hT
  let Binv : (s : Fin 4) → Matrix (Fin (dim s)) (Fin (dim s)) ℂ :=
    fun s => ((B s).det)⁻¹ • (B s).adjugate
  have hmul : (fun s => Binv s * B s) = (fun _ => 1) := by
    funext s
    have hdet : (B s).det ≠ 0 := (c64_isUnit_det_of_localInvertible B hB s).ne_zero
    simp only [Binv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet,
      one_smul]
  have hid : localFilterAct (fun _ : Fin 4 => (1 : Matrix _ _ ℂ)) T = T := by
    ext y
    simp only [localFilterAct, Matrix.one_apply]
    trans (∑ x, if y = x then T x else 0)
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte, Finset.prod_const_one, one_mul]
      · have hex : ∃ s, y s ≠ x s := Function.ne_iff.mp hyx
        obtain ⟨s, hs⟩ := hex
        have hprod : (∏ t : Fin 4, if y t = x t then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, ↓reduceIte])
        simp only [hyx, hprod, ↓reduceIte, zero_mul]
    · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h1 : localFilterAct Binv (localFilterAct B T) = T := by
    rw [← c64_localFilterAct_mul, hmul, hid]
  rw [h0] at h1
  have hzero : localFilterAct Binv (0 : Tensor 4 dim) = 0 := by
    ext y; simp only [localFilterAct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rw [hzero] at h1
  exact h1.symm

lemma c64_D02q_D13q_crofton_le_all_q (q n : ℕ) (hq : 1 ≤ q)
    (A : (s : Fin 4) → Matrix (Fin (powDim4 (c61_dSum q) n s))
      (Fin (powDim4 (c61_dSum q) n s)) ℂ)
    (hA : localInvertible A) :
    squareCroftonEntropy (localFilterAct A (tensorPow4 (c63_D02q_D13q q) n)) ≤
      (n : ℝ) * (2 + Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2)) +
        4 * (1 - Real.sqrt 2 / 2) * (Real.log ((n : ℝ) + 1) / Real.log 2) +
        4 * (Real.sqrt 2 - 1) := by
  obtain ⟨U, blk, hU₁, hU₂, hcard, hvan⟩ := c64_exists_flag_unitary_dSum q n A hA
  let B : (s : Fin 4) → Matrix (Fin (powDim4 (c61_dSum q) n s))
      (Fin (powDim4 (c61_dSum q) n s)) ℂ := fun s => (U s).conjTranspose * A s
  have hB : localInvertible B := c58_localInvertible_conjTranspose_mul U A hU₁ hU₂ hA
  have hZ : localFilterAct B (tensorPow4 (c63_D02q_D13q q) n) ≠ 0 :=
    c64_localFilterAct_ne_zero_of_localInvertible B hB (c63_D02q_D13q_pow_ne_zero q n hq)
  have hU_inv : squareCroftonEntropy (localFilterAct A (tensorPow4 (c63_D02q_D13q q) n)) =
      squareCroftonEntropy (localFilterAct B (tensorPow4 (c63_D02q_D13q q) n)) := by
    have hmul : localFilterAct B (tensorPow4 (c63_D02q_D13q q) n) =
        localFilterAct (fun s => (U s).conjTranspose)
          (localFilterAct A (tensorPow4 (c63_D02q_D13q q) n)) :=
      c64_localFilterAct_mul (fun s => (U s).conjTranspose) A _
    rw [hmul]
    symm
    apply c37_squareCroftonEntropy_localFilterAct_unitary
    intro s
    simp only [Matrix.conjTranspose_conjTranspose]
    exact ⟨hU₁ s, hU₂ s⟩
  rw [hU_inv]
  have hdef : squareCroftonEntropy (localFilterAct B (tensorPow4 (c63_D02q_D13q q) n)) =
      (1 - Real.sqrt 2 / 2) *
        (∑ s : Fin 4, cutEntropy (localFilterAct B (tensorPow4 (c63_D02q_D13q q) n)) {s}) +
      (Real.sqrt 2 - 1) *
        (cutEntropy (localFilterAct B (tensorPow4 (c63_D02q_D13q q) n)) ({0, 1} : Finset (Fin 4)) +
         cutEntropy (localFilterAct B (tensorPow4 (c63_D02q_D13q q) n)) ({1, 2} : Finset (Fin 4))) := by
    simp only [squareCroftonEntropy, Fin.sum_univ_four]
  rw [hdef]
  exact c63_flag_crofton_sum_le_all_q q n hq B hB hZ blk hcard hvan

lemma c64_squareCroftonPrice_le_of_invertible {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (B : ℝ)
    (hB : ∀ A, localInvertible A → squareCroftonEntropy (localFilterAct A T) ≤ B) :
    squareCroftonSup T ≤ B := by
  unfold squareCroftonSup
  apply csSup_le
  · refine ⟨squareCroftonEntropy (localFilterAct (fun _ => 1) T), fun _ => 1, ?_, rfl⟩
    intro s; exact isUnit_one
  · rintro _ ⟨A, hA, rfl⟩
    exact hB A hA

lemma c64_regPrice_le_of_log_const_bound {dim : Fin 4 → ℕ} (T : Tensor 4 dim) (hT : T ≠ 0)
    (B C D : ℝ) (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      squareCroftonSup (tensorPow4 T n) ≤
        (n : ℝ) * B + C * (Real.log ((n : ℝ) + 1) / Real.log 2) + D) :
    qte_regSquareCroftonPrice T ≤ B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set δ : ℝ := ε * Real.log 2 / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  set K : ℝ := (C / Real.log 2) * (δ - 1 - Real.log δ) + D
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * (|K| + 1) / ε))
  apply le_of_tendsto (qte_reg_exists hT)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hN1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := le_of_lt (lt_of_lt_of_le hN1 hn_cast)
  have hn1 : 1 ≤ n := by exact_mod_cast hn1_real
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_le : Real.log ((n : ℝ) + 1) ≤ δ * ((n : ℝ) + 1) - 1 - Real.log δ := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < δ * ((n : ℝ) + 1) by positivity)
    rw [Real.log_mul hδ.ne' (by positivity)] at h1
    linarith
  have hC2 : 0 ≤ C / Real.log 2 := by positivity
  have h1 : C * (Real.log ((n : ℝ) + 1) / Real.log 2) + D ≤ (C / Real.log 2 * δ) * (n : ℝ) + K := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le hC2
    have heq1 : C * (Real.log ((n : ℝ) + 1) / Real.log 2) =
        (C / Real.log 2) * Real.log ((n : ℝ) + 1) := by ring
    have heq2 : (C / Real.log 2) * (δ * ((n : ℝ) + 1) - 1 - Real.log δ) + D =
        (C / Real.log 2 * δ) * (n : ℝ) + K := by ring
    linarith
  have h2 : C / Real.log 2 * δ ≤ ε / 2 := by
    have hC1pos : (0 : ℝ) < C + 1 := by linarith
    have heq : C / Real.log 2 * δ = C / (C + 1) * (ε / 2) := by
      simp only [δ]; field_simp
    rw [heq]
    have hle1 : C / (C + 1) ≤ 1 := (div_le_one hC1pos).mpr (by linarith)
    nlinarith
  have h3 : K ≤ (ε / 2) * (n : ℝ) := by
    have hn_gt : 2 * (|K| + 1) / ε < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN hn_cast)
    have hmul : 2 * (|K| + 1) < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_gt
    linarith [le_abs_self K]
  have hbd := hbound n hn1
  rw [div_le_iff₀ hn_pos]
  nlinarith

theorem c64_regSquareCroftonPrice_D02q_D13q_le (q : ℕ) (hq : 1 ≤ q) :
    qte_regSquareCroftonPrice (c63_D02q_D13q q) ≤
      2 + Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) := by
  have hsq_le : Real.sqrt 2 ≤ 2 := by
    have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have hsq_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    have : Real.sqrt 1 ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    simpa only [Real.sqrt_one] using this
  exact c64_regPrice_le_of_log_const_bound (c63_D02q_D13q q) (c63_D02q_D13q_ne_zero q hq)
    (2 + Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2))
    (4 * (1 - Real.sqrt 2 / 2)) (4 * (Real.sqrt 2 - 1))
    (by linarith) (by linarith)
    (fun n _ => c64_squareCroftonPrice_le_of_invertible _ _ (fun A hA =>
      c64_D02q_D13q_crofton_le_all_q q n hq A hA))

theorem c64_regSquareCroftonPrice_D02q_directSum_D13q_le (q : ℕ) (hq : 1 ≤ q) :
    qte_regSquareCroftonPrice (directSum (D02q q) (D13q q)) ≤
      2 + Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) := by
  rw [← c64_D02q_D13q_eq_directSum]
  exact c64_regSquareCroftonPrice_D02q_D13q_le q hq

lemma c64_regZeta_D02q_directSum_D13q_of_lower (q : ℕ) (hq : 1 ≤ q)
    (h02 : Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) ≤ qte_regSquareCroftonPrice (D02q q))
    (h13 : Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) ≤ qte_regSquareCroftonPrice (D13q q)) :
    c55_regZeta (directSum (D02q q) (D13q q)) =
      c55_regZeta (D02q q) + c55_regZeta (D13q q) ∧
    qte_regSquareCroftonPrice (D02q q) = Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) ∧
    qte_regSquareCroftonPrice (D13q q) = Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) ∧
    qte_regSquareCroftonPrice (directSum (D02q q) (D13q q)) =
      2 + Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2) := by
  set L : ℝ := Real.sqrt 2 * (Real.log (q : ℝ) / Real.log 2)
  set z : ℝ := (2 : ℝ) ^ (L / 2)
  have hz02 : z ≤ c55_regZeta (D02q q) := by
    simp only [c55_regZeta]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hz13 : z ≤ c55_regZeta (D13q q) := by
    simp only [c55_regZeta]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsuper := c55_regZeta_directSum_superadd (D02q q) (D13q q)
    (c60_D02_ne_zero q hq) (c60_D13_ne_zero q hq)
  have hupper_p := c64_regSquareCroftonPrice_D02q_directSum_D13q_le q hq
  have hupper_z : c55_regZeta (directSum (D02q q) (D13q q)) ≤ 2 * z := by
    simp only [c55_regZeta]
    calc (2 : ℝ) ^ (qte_regSquareCroftonPrice (directSum (D02q q) (D13q q)) / 2)
        ≤ (2 : ℝ) ^ (1 + L / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * z := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have heq_z : c55_regZeta (directSum (D02q q) (D13q q)) =
      c55_regZeta (D02q q) + c55_regZeta (D13q q) := by linarith
  have heq02_z : c55_regZeta (D02q q) = z := by linarith
  have heq13_z : c55_regZeta (D13q q) = z := by linarith
  have heqsum_z : c55_regZeta (directSum (D02q q) (D13q q)) = (2 : ℝ) ^ (1 + L / 2) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; linarith
  have hrpow_inj : ∀ a b : ℝ, (2 : ℝ) ^ (a / 2) = (2 : ℝ) ^ (b / 2) → a = b := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)) hab
    · exact ne_of_gt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)) hab
  refine ⟨heq_z, hrpow_inj _ _ heq02_z, hrpow_inj _ _ heq13_z, ?_⟩
  apply hrpow_inj
  simpa only [c55_regZeta, show (2 + L) / 2 = 1 + L / 2 by ring] using heqsum_z

lemma c65_E01_ne_zero : E01 ≠ 0 := by
  intro h
  have h0 : E01 (fun s => ⟨0, by fin_cases s <;> decide⟩) = 0 := by
    rw [h]; rfl
  simp only [E01, ↓reduceIte, one_ne_zero] at h0

lemma c65_kronecker_isUnit_det {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    IsUnit (Matrix.kroneckerMap (· * ·) A B).det := by
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have hmul :
      Matrix.kroneckerMap (· * ·) A B * Matrix.kroneckerMap (· * ·) A⁻¹ B⁻¹ = 1 := by
    rw [← Matrix.mul_kronecker_mul, hAinv, hBinv, Matrix.one_kronecker_one]
  have hdet :
      (Matrix.kroneckerMap (· * ·) A B).det *
        (Matrix.kroneckerMap (· * ·) A⁻¹ B⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

lemma c65_E01_E12_bound_lt_naive :
    9 * (1 - Real.sqrt 2 / 2) +
      2 * (3 * Real.sqrt 2 / 2 - 2) * (Real.log 3 / Real.log 2) <
    (1 - Real.sqrt 2 / 2) * (3 + 2 * (Real.log 3 / Real.log 2)) +
      2 * (Real.sqrt 2 - 1) * (Real.log 3 / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : Real.sqrt 2 < 2 := by
    have h1 : (2 : ℝ) < 2 ^ 2 := by norm_num
    have h2 : Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h2
  have hw1 : 0 < 1 - Real.sqrt 2 / 2 := by linarith
  have h98 : (3 : ℝ) * Real.log 2 < 2 * Real.log 3 := by
    have hlt : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have hlog32 : (3 : ℝ) < 2 * (Real.log 3 / Real.log 2) := by
    rw [show 2 * (Real.log 3 / Real.log 2) = (2 * Real.log 3) / Real.log 2 by ring]
    exact (lt_div_iff₀ hlog2).mpr h98
  have hdiff :
      ((1 - Real.sqrt 2 / 2) * (3 + 2 * (Real.log 3 / Real.log 2)) +
        2 * (Real.sqrt 2 - 1) * (Real.log 3 / Real.log 2)) -
      (9 * (1 - Real.sqrt 2 / 2) +
        2 * (3 * Real.sqrt 2 / 2 - 2) * (Real.log 3 / Real.log 2)) =
      2 * (1 - Real.sqrt 2 / 2) * (2 * (Real.log 3 / Real.log 2) - 3) := by ring
  nlinarith

lemma c65_cutEntropy_eq_log_of_uniform_diag {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) (q : ℕ) (hq : 1 ≤ q)
    (hcard : Fintype.card ((s : L) → Fin (dim s.1)) = q)
    (hdiag : reducedDensityMatrix T L =
      Matrix.diagonal (fun _ => (((q : ℝ)⁻¹ : ℝ) : ℂ))) :
    cutEntropy T L = Real.log (q : ℝ) / Real.log 2 := by
  unfold cutEntropy
  rw [c3_cutEntropy_diagonal_matrix (reducedDensityMatrix_isHermitian T L)
      (fun _ => (q : ℝ)⁻¹) hdiag]
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Real.log_inv]
  field_simp [hqne]

lemma c65_bell_tensorNormSq {dim : Fin 4 → ℕ} (u v : Fin 4) (huv : u ≠ v)
    (q : ℕ) (hu : dim u = q) (hv : dim v = q)
    (hother : ∀ s, s ≠ u → s ≠ v → dim s = 1)
    (T : Tensor 4 dim) (hT : ∀ x, T x = if (x u).1 = (x v).1 then 1 else 0) :
    tensorNormSq T = (q : ℝ) := by
  let e : Fin q → (s : Fin 4) → Fin (dim s) := fun i s =>
    if h1 : s = u then ⟨i.1, by have := i.2; rw [h1, hu]; exact this⟩
    else if h2 : s = v then ⟨i.1, by have := i.2; rw [h2, hv]; exact this⟩
    else ⟨0, by have := hother s h1 h2; omega⟩
  have he_inj : Function.Injective e := by
    intro i j hij
    have hval : (e i u).1 = (e j u).1 := by rw [hij]
    simp only [e, ↓reduceDIte] at hval
    exact Fin.ext hval
  have hfilt : Finset.univ.filter (fun x : (s : Fin 4) → Fin (dim s) => (x u).1 = (x v).1) =
      Finset.univ.image e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hxv
      refine ⟨⟨(x u).1, by have := (x u).2; omega⟩, ?_⟩
      funext s
      by_cases h1 : s = u
      · subst h1; exact Fin.ext (by simp only [e, ↓reduceDIte])
      · by_cases h2 : s = v
        · subst h2; exact Fin.ext (by simp only [e, h1, ↓reduceDIte]; exact hxv)
        · have hx0 : (x s).1 = 0 := by have := (x s).2; have := hother s h1 h2; omega
          exact Fin.ext (by simp only [e, h1, h2, ↓reduceDIte]; exact hx0.symm)
    · rintro ⟨i, rfl⟩
      simp only [e, huv.symm, ↓reduceDIte]
  have hsum : tensorNormSq T =
      ∑ x : (s : Fin 4) → Fin (dim s), (if (x u).1 = (x v).1 then (1 : ℝ) else 0) := by
    unfold tensorNormSq
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hT x]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, hfilt, Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]

lemma c65_bell_rdm_sum {dim : Fin 4 → ℕ} (u v : Fin 4)
    (q : ℕ) (hu : dim u = q) (hv : dim v = q)
    (hother : ∀ s, s ≠ u → s ≠ v → dim s = 1)
    (T : Tensor 4 dim) (hT : ∀ x, T x = if (x u).1 = (x v).1 then 1 else 0)
    (L : Finset (Fin 4)) (huL : u ∈ L) (hvL : v ∉ L)
    (a₁ a₂ : (s : L) → Fin (dim s.1)) :
    (∑ b : (s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1),
      T (combineIdx L a₁ b) * star (T (combineIdx L a₂ b))) =
    if a₁ = a₂ then (1 : ℂ) else 0 := by
  by_cases ha : a₁ = a₂
  · subst ha
    let b₀ : (s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1) := fun s =>
      if hs : s.1 = v then
        ⟨(a₁ ⟨u, huL⟩).1, by rw [hs, hv, ← hu]; exact (a₁ ⟨u, huL⟩).2⟩
      else ⟨0, by have := hother s.1 (fun h => s.2 (h ▸ huL)) hs; omega⟩
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b₀]
    · have hbu : (combineIdx L a₁ b₀ u).1 = (combineIdx L a₁ b₀ v).1 := by
        simp only [combineIdx, huL, hvL, ↓reduceDIte, b₀]
      simp only [hT, hbu, ↓reduceIte, star_one, mul_one]
    · intro b _ hb
      have hne : (a₁ ⟨u, huL⟩).1 ≠ (b ⟨v, hvL⟩).1 := by
        intro heq
        apply hb
        funext s
        by_cases hs : s.1 = v
        · have hsv : s = ⟨v, hvL⟩ := Subtype.ext hs
          subst hsv; exact Fin.ext (by simp only [b₀, ↓reduceDIte]; exact heq.symm)
        · have hb0 : (b s).1 = 0 := by
            have := (b s).2; have := hother s.1 (fun h => s.2 (h ▸ huL)) hs; omega
          exact Fin.ext (by simp only [b₀, hs, ↓reduceDIte]; exact hb0)
      have hneq : (combineIdx L a₁ b u).1 ≠ (combineIdx L a₁ b v).1 := by
        simp only [combineIdx, huL, hvL, ↓reduceDIte]; exact hne
      simp only [hT, hneq, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  · simp only [ha, ↓reduceIte]
    have hne : (a₁ ⟨u, huL⟩).1 ≠ (a₂ ⟨u, huL⟩).1 := by
      intro heq
      apply ha
      funext s
      by_cases hs : s.1 = u
      · have hsu : s = ⟨u, huL⟩ := Subtype.ext hs
        subst hsu; exact Fin.ext heq
      · have := (a₁ s).2; have := (a₂ s).2
        have := hother s.1 hs (fun h => hvL (h ▸ s.2))
        exact Fin.ext (by omega)
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [hT, combineIdx, huL, hvL, ↓reduceDIte]
    by_cases h1 : (a₁ ⟨u, huL⟩).1 = (b ⟨v, hvL⟩).1
    · have h2 : (a₂ ⟨u, huL⟩).1 ≠ (b ⟨v, hvL⟩).1 := by omega
      simp only [h1, h2, ↓reduceIte, star_zero, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

lemma c65_bell_cutEntropy {dim : Fin 4 → ℕ} (u v : Fin 4) (huv : u ≠ v)
    (q : ℕ) (hq : 1 ≤ q) (hu : dim u = q) (hv : dim v = q)
    (hother : ∀ s, s ≠ u → s ≠ v → dim s = 1)
    (T : Tensor 4 dim) (hT : ∀ x, T x = if (x u).1 = (x v).1 then 1 else 0)
    (L : Finset (Fin 4)) (huL : u ∈ L) (hvL : v ∉ L) :
    cutEntropy T L = Real.log (q : ℝ) / Real.log 2 := by
  have hnorm : tensorNormSq T = (q : ℝ) :=
    c65_bell_tensorNormSq u v huv q hu hv hother T hT
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : Fintype.card ((s : L) → Fin (dim s.1)) = q := by
    let f : Fin q ≃ ((s : L) → Fin (dim s.1)) :=
      { toFun := fun i s =>
          if hs : s.1 = u then ⟨i.1, by have := i.2; rw [hs, hu]; exact this⟩
          else ⟨0, by have := hother s.1 hs (fun h => hvL (h ▸ s.2)); omega⟩
        invFun := fun a => ⟨(a ⟨u, huL⟩).1, by rw [← hu]; exact (a ⟨u, huL⟩).2⟩
        left_inv := fun i => Fin.ext (by simp)
        right_inv := fun a => by
          funext s
          by_cases hs : s.1 = u
          · have hsu : s = ⟨u, huL⟩ := Subtype.ext hs
            subst hsu; exact Fin.ext (by simp)
          · have ha0 : (a s).1 = 0 := by
              have := (a s).2; have := hother s.1 hs (fun h => hvL (h ▸ s.2)); omega
            exact Fin.ext (by simp [hs, ha0]) }
    rw [← Fintype.card_congr f, Fintype.card_fin]
  have hdiag : reducedDensityMatrix T L =
      Matrix.diagonal (fun _ => (((q : ℝ)⁻¹ : ℝ) : ℂ)) := by
    ext a₁ a₂
    have hsq : ((Real.sqrt (q : ℝ) : ℂ)⁻¹) * star ((Real.sqrt (q : ℝ) : ℂ)⁻¹) =
        (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
          ← mul_inv, Real.mul_self_sqrt (le_of_lt hqpos)]
    have hmul : reducedDensityMatrix T L a₁ a₂ =
        (((q : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ b : (s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1),
            T (combineIdx L a₁ b) * star (T (combineIdx L a₂ b)) := by
      unfold reducedDensityMatrix normalizeTensor
      rw [hnorm]
      have hterm : ∀ b : (s : {s : Fin 4 // s ∉ L}) → Fin (dim s.1),
          (T (combineIdx L a₁ b) / (Real.sqrt (q : ℝ) : ℂ)) *
            star (T (combineIdx L a₂ b) / (Real.sqrt (q : ℝ) : ℂ)) =
          (((q : ℝ)⁻¹ : ℝ) : ℂ) * (T (combineIdx L a₁ b) * star (T (combineIdx L a₂ b))) := by
        intro b
        rw [div_eq_mul_inv, div_eq_mul_inv, star_mul,
            show (T (combineIdx L a₁ b) * (Real.sqrt (q : ℝ) : ℂ)⁻¹) *
              (star ((Real.sqrt (q : ℝ) : ℂ)⁻¹) * star (T (combineIdx L a₂ b))) =
              ((Real.sqrt (q : ℝ) : ℂ)⁻¹ * star ((Real.sqrt (q : ℝ) : ℂ)⁻¹)) *
                (T (combineIdx L a₁ b) * star (T (combineIdx L a₂ b))) by ring, hsq]
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hmul, c65_bell_rdm_sum u v q hu hv hother T hT L huL hvL a₁ a₂]
    by_cases ha : a₁ = a₂
    · subst ha; simp only [↓reduceIte, mul_one, Matrix.diagonal_apply_eq]
    · simp only [ha, ↓reduceIte, mul_zero]
      rw [Matrix.diagonal_apply_ne _ ha]
  exact c65_cutEntropy_eq_log_of_uniform_diag T L q hq hcard hdiag

end QTE
