import LinearArboricity.CoverMerge

/-! A simultaneous halving round. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cover

universe u v
variable {V : Type u} [Fintype V] {I : Type v} [Nonempty I]
  {G : SimpleGraph V} {F : I × Bool → SimpleGraph V}

lemma Pack.merged_defect (h : Pack G F) (z : I × Finset V → Bool) {x : V}
    (hx : x ∈ defects (Cover.merge F z)) : x ∈ defects F ∧ (index F x).2 = z (input F x) := by
  obtain ⟨i, hi⟩ := mem_defects.mp hx
  have hn : x ∉ (F (i, z (slot F i x))).support := hi
  refine ⟨mem_defects.mpr ⟨_, hn⟩, ?_⟩
  rw [input, h.index_eq hn]

variable {A : Finset (Finset V)} {d : ℕ}

noncomputable def factor (d : ℕ) := (1 + slack d) / 2

lemma Pack.round [Fintype I] (h : Pack G F) (hd : Large d) (ha : Tested A d) :
    ∃ B : I → SimpleGraph V, Pack G B ∧ ∀ S ∈ A, ((S ∩ defects B).card : ℝ) ≤
      factor d * (S ∩ defects F).card + 2 * error d := by
  let E := fun b => (defects F).filter fun x => (index F x).2 = b
  have he : E false ∪ E true = defects F := by
    ext x
    simp only [E, mem_union, mem_filter]
    cases (index F x).2 <;> simp
  have hdis : Disjoint (E false) (E true) := by
    apply disjoint_left.mpr
    intro x h1 h2
    exact Bool.noConfusion ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  obtain ⟨z, hz⟩ := sample_bits hd (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    ha (input F) E (by rw [he]; exact h.input_bound)
  refine ⟨Cover.merge F z, h.merge z, ?_⟩
  intro S hs
  let X := S ∩ E false
  let Y := S ∩ E true
  let B := fun x => z (input F x) = true
  have hu : X.card + Y.card = (S ∩ defects F).card := by
    rw [← card_union_of_disjoint (hdis.mono
      (show X ⊆ E false from inter_subset_right) (show Y ⊆ E true from inter_subset_right))]
    unfold X Y
    rw [← inter_union_distrib_left, he]
  have hsub : S ∩ defects (Cover.merge F z) ⊆ X.filter (fun x => ¬ B x) ∪ Y.filter B := by
    intro x hx
    obtain ⟨hx', hh⟩ := mem_inter.mp hx
    obtain ⟨hm, hbit⟩ := h.merged_defect z hh
    by_cases hb : B x
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hx', mem_filter.mpr
        ⟨hm, hbit.trans hb⟩⟩, hb⟩)
    · have h0 := Bool.eq_false_iff.mpr hb
      exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hx', mem_filter.mpr
        ⟨hm, hbit.trans h0⟩⟩, hb⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := filter_card_add_filter_neg_card_eq_card (s := X) B
  have h3 : ((S ∩ defects (Cover.merge F z)).card : ℝ) + (X.filter B).card ≤
      X.card + ((Y.filter B).card : ℝ) := by
    exact_mod_cast (show (S ∩ defects (Cover.merge F z)).card + (X.filter B).card ≤
      X.card + (Y.filter B).card by omega)
  have hx : (1 - slack d) * (1 / 2) * X.card - error d ≤ ((X.filter B).card : ℝ) :=
    hz S hs false
  have hy : ((Y.filter B).card : ℝ) ≤ (1 + slack d) * (1 / 2) * Y.card + error d :=
    hz S hs true
  rw [← hu, Nat.cast_add, factor]
  linarith only [h3, hx, hy]

lemma iterate {k : ℕ} {B : Fin (2 ^ k) → SimpleGraph V} (h : Pack G B)
    (hd : Large d) (ha : Tested A d) :
    ∃ M, M ≤ G ∧ (∀ x, M.degree x ≤ 1) ∧ ∀ S ∈ A, ((S ∩ missed M).card : ℝ) ≤
      factor d ^ k * (S ∩ defects B).card + 6 * error d * (1 - factor d ^ k) := by
  induction k with
  | zero =>
    let j : Fin (2 ^ 0) := ⟨0, by decide⟩
    refine ⟨B j, h.sub _, h.degree _, ?_⟩
    intro S _
    simp only [pow_zero, one_mul, sub_self, mul_zero, add_zero]
    refine Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) ?_))
    exact fun _ hx => mem_defects.mpr ⟨j, mem_missed.mp hx⟩
  | succ k ih =>
    let e : (Fin (2 ^ k) × Bool) ↪ Fin (2 ^ (k + 1)) :=
      (Fintype.equivOfCardEq (by simp [pow_succ])).toEmbedding
    obtain ⟨C, hC, hround⟩ := (h.reindex e).round hd ha
    obtain ⟨M, hM, hm, hb⟩ := ih hC
    refine ⟨M, hM, hm, ?_⟩
    intro S hs
    have hsub : defects (B ∘ e) ⊆ defects B := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_defects.mp hx
      exact mem_defects.mpr ⟨e i, hi⟩
    have hh : ((S ∩ defects (B ∘ e)).card : ℝ) ≤ (S ∩ defects B).card := by
      exact_mod_cast card_le_card (inter_subset_inter (Subset.refl S) hsub)
    have hf : 0 ≤ factor d := by unfold factor; linarith [hd.slack_le.1]
    have hf' : factor d ≤ 2 / 3 := by unfold factor; linarith [hd.slack_le.2]
    have he : 0 ≤ error d := by unfold error; positivity
    rw [pow_succ]
    linarith only [hb S hs, mul_le_mul_of_nonneg_left (hround S hs) (pow_nonneg hf k),
      mul_le_mul_of_nonneg_left hh (mul_nonneg (pow_nonneg hf k) hf),
      mul_le_mul_of_nonneg_right hf' (mul_nonneg he (pow_nonneg hf k))]

end LinearArboricity.Cover
