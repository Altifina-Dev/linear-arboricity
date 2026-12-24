import LinearArboricity.CutTransferLayerClaim

/-! Disjoint random layers of several different prescribed sizes. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] [Nonempty U] {E : U → U → Prop}
    {ζ t : ℝ} {w : I → ℕ} {S : I → Finset U}

structure Reserves (E : U → U → Prop) (ζ t : ℝ) (w : I → ℕ) (S : I → Finset U) : Prop where
  size : ∀ i, (S i).card = w i
  sep : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  incoming : ∀ i, GoodLayer E (ζ^50) t (1/ζ^4) (w i/(Fintype.card U : ℝ)) (S i)
  outgoing : ∀ i, GoodLayer (fun v u ↦ E u v) (ζ^50) t (1/ζ^4)
    (w i/(Fintype.card U : ℝ)) (S i)

omit [Nonempty U] in
theorem reserve_templates (hw : ∑ i, w i ≤ Fintype.card U) :
    ∃ T : I → Finset U, (∀ i, (T i).card = w i) ∧ ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
  obtain ⟨f⟩ : Nonempty ((Σ i, Fin (w i)) ↪ U) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sigma] using hw)
  let T (i : I) := univ.image fun j : Fin (w i) ↦ f ⟨i, j⟩
  refine ⟨T, fun i ↦ ?_, fun i j hij ↦ disjoint_left.mpr fun x hx hy ↦ ?_⟩
  · have hinj : Function.Injective (fun j : Fin (w i) ↦ f ⟨i, j⟩) := by
      intro x y he
      simpa using f.injective he
    unfold T
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, hab⟩ := mem_image.mp hy
    exact hij (congrArg Sigma.fst (f.injective hab.symm))

theorem ArcHypotheses.reserve (h : ArcHypotheses E ζ t)
    (hw : ∑ i, w i ≤ Fintype.card U)
    (hl : ∀ i, ⌊(Fintype.card U : ℝ) / ζ^40⌋₊ ≤ w i) :
    ∃ S, Reserves E ζ t w S := by
  have hp := h.pos
  have hm : 1 ≤ ⌊(Fintype.card U : ℝ) / ζ^40⌋₊ :=
    Nat.le_floor (by norm_num; linarith only [(le_div_iff₀ (pow_pos hp _)).mpr h.lower_order])
  have hi : Fintype.card I ≤ Fintype.card U :=
    le_trans (by simpa using sum_le_sum (s := univ) (fun i _ ↦ hm.trans (hl i))) hw
  obtain ⟨T, hc, hd⟩ := reserve_templates hw
  obtain ⟨e, hg, _⟩ := h.choose_layers T hi (fun i ↦ by rw [hc]; exact hl i)
  simp only [hc] at hg
  exact ⟨fun i ↦ (T i).image e, fun i ↦ (card_image_of_injective _ e.injective).trans (hc i),
    fun i j hij ↦ (disjoint_image e.injective).mpr (hd i j hij),
    fun i ↦ (hg i).1, fun i ↦ (hg i).2⟩

end LinearArboricity.Cut
