import LinearArboricity.DenseCorners

/-! A bound on the number of triples that use a fixed color label,
summed over batches. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template.Plan

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ}
    {L : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {μ δ : ℝ} {ω : Placement n} {P : Finset (Cell n)}

variable (D : Plan f ω P B m μ δ)

noncomputable def usesBase (c : Label n) := univ.filter fun e => (D.base e).2 = c
noncomputable def usesAux (c : Label n) := univ.filter fun e => D.label e = c

lemma base_load (hb : Bounded f B m μ δ) (c : Label n) :
    ((D.usesBase c).card : ℝ) ≤ 1936 * δ * m := by
  let A := fun j => univ.filter fun e : Requests L r =>
    source e = f.paint ω j c ∨ B.dest e = f.paint ω j c
  have hs : D.usesBase c ⊆ univ.biUnion A := by
    intro e he
    have hc := (mem_filter.mp he).2
    have hh : D.cycle.color e = f.paint ω (D.base e).1 c := by
      apply (f.placed ω).inks.injective
      rw [f.placed_paint]
      exact Prod.ext rfl hc
    refine mem_biUnion.mpr ⟨(D.base e).1, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [← hh]
    exact (D.cycle.covers e).imp (fun h => h.1.symm) (fun h => h.1.symm)
  have hc : (D.usesBase c).card ≤ ∑ j, (A j).card :=
    (card_le_card hs).trans card_biUnion_le
  calc
    _ ≤ ∑ j, ((A j).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _ : Batch, (176 * δ * m) := sum_le_sum (fun j _ => (hb.at_color (f.paint ω j c)).2)
    _ = _ := by simp [Batch]; ring

lemma aux_load (c : Label n) :
    ((D.usesAux c).card : ℝ) ≤ 16 * δ * m := by
  refine le_trans ?_ (D.chosen.sparse (none, c))
  norm_cast
  refine card_le_card_of_injOn _ ?_ D.chosen.separate.injOn
  intro e he
  exact mem_filter.mpr ⟨(mem_sdiff.mp (D.chosen.fresh e)).1, (mem_filter.mp he).2⟩

noncomputable def around (e : Requests L r) : Finset (Triple (Requests L r)) :=
  {Sum.inl e, Sum.inl (D.cycle.next e)} ∪ (Polygon.faces D.polygons e).image Sum.inr

lemma around_card (e : Requests L r) : (D.around e).card ≤ 5 :=
  (card_union_le _ _).trans (Nat.add_le_add card_le_two (card_image_le.trans (D.triangles.few e)))

lemma fixed_le {E : Type*} (A C : Finset E) (R : E → Finset (Ink n)) (l : Line n)
    (h : ∀ t ∈ A, ∀ i ∈ R t, (none, i.2) = l → t ∈ C) : fixedCount A R l ≤ C.card := by
  apply card_le_card
  intro t ht
  obtain ⟨ht, i, hi, he⟩ := mem_filter.mp ht
  exact h t ht i hi he

lemma corner_load (hb : Bounded f B m μ δ) (l : Line n) :
    (fixedCount D.triples D.corners l : ℝ) ≤ 2016 * δ * m := by
  let c := l.2
  have hh : fixedCount D.triples D.corners l ≤
      (D.usesBase c).card + (D.usesAux c).card * 5 := by
    refine le_trans ?_ ((card_union_le ((D.usesBase c).image Sum.inl)
      ((D.usesAux c).biUnion D.around)).trans (Nat.add_le_add card_image_le
        (card_biUnion_le_card_mul _ _ _ (fun e _ => D.around_card e))))
    apply fixed_le
    intro t ht i hi he
    have hc : i.2 = c := congrArg Prod.snd he
    cases t with
    | inl e =>
      rw [corners, mem_insert, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · refine mem_union_right _ (mem_biUnion.mpr
          ⟨D.cycle.next.symm e, mem_filter.mpr ⟨mem_univ _, hc⟩, ?_⟩)
        exact mem_union_left _ (by simp)
      · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hc⟩))
      · exact mem_union_right _ (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hc⟩,
          mem_union_left _ (mem_insert_self _ _)⟩)
    | inr t =>
      obtain ⟨e, het, rfl⟩ := mem_image.mp hi
      exact mem_union_right _ (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hc⟩,
        mem_union_right _ (mem_image_of_mem _ (faces_mem ((D.right_mem t).mp ht) het))⟩)
  exact le_trans (by exact_mod_cast hh :
    (fixedCount D.triples D.corners l : ℝ) ≤ (D.usesBase c).card + (D.usesAux c).card * (5 : ℝ))
    (by linarith only [D.base_load hb c, D.aux_load c])

end LinearArboricity.Dense.Template.Plan
