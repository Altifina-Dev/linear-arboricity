import LinearArboricity.DenseTriangulate

/-! Choice of batches for the auxiliary colors, v44 §5.3. We must
avoid both original batches, at most four polygon neighbors, and the
possible request that starts at the other end of the same edge. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {E : Type*}

lemma avoid_seven (s t : E → Batch) (D : E → Finset E)
    (hs : ∀ e f, f ∈ D e → e ∈ D f) (hn : ∀ e, e ∉ D e) (hc : ∀ e, (D e).card ≤ 5)
    (A : Finset E) :
    ∃ b : E → Batch, (∀ e ∈ A, b e ≠ s e ∧ b e ≠ t e) ∧
      ∀ e ∈ A, ∀ f ∈ A, f ∈ D e → b e ≠ b f := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert e A he ih =>
    obtain ⟨b, hb, hd⟩ := ih
    let B := {s e, t e} ∪ (D e).image b
    have hh : B.card ≤ 7 :=
      (card_union_le _ _).trans (Nat.add_le_add card_le_two (card_image_le.trans (hc e)))
    obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
      (show B.card < (univ : Finset Batch).card from lt_of_le_of_lt hh (by simp [Batch]))
    have ha (f) (hf : f ∈ A) : Function.update b e j f = b f :=
      Function.update_of_ne (show f ≠ e from fun h => he (h ▸ hf)) _ _
    have hj' (f) (hf : f ∈ D e) : j ≠ b f :=
      fun h => hj (mem_union_right _ (mem_image.mpr ⟨f, hf, h.symm⟩))
    refine ⟨Function.update b e j, ?_, ?_⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf
      · rw [Function.update_self]
        exact ⟨fun h => hj (mem_union_left _ (mem_insert.mpr (.inl h))),
          fun h => hj (mem_union_left _ (mem_insert.mpr (.inr (mem_singleton.mpr h))))⟩
      · rw [ha f hf]
        exact hb f hf
    · intro f hf g hg h
      rcases mem_insert.mp hf with hfe | hf' <;> rcases mem_insert.mp hg with hge | hg'
      · subst f g
        exact False.elim (hn _ h)
      · subst f
        rw [Function.update_self, ha _ hg']
        exact hj' _ h
      · subst g
        rw [ha _ hf', Function.update_self]
        exact (hj' _ (hs _ _ h)).symm
      · rw [ha _ hf', ha _ hg']
        exact hd _ hf' _ hg' h

variable {V : Type u} [Fintype V] {U : Finset V} {q n : ℕ}
    {L : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {e e' : Requests L r}

def clash (B : Book L r) (e e' : Requests L r) : Prop :=
  source e = source e' ∧ e.1 = B.via e' ∧ B.via e = e'.1

lemma clash_symm (h : clash B e e') : clash B e' e :=
  ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩

lemma clash_size (B : Book L r) (e : Requests L r) :
    (univ.filter (clash B e)).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨hi, hx, hy⟩ := (mem_filter.mp hu).2
  obtain ⟨hj, hx', hy'⟩ := (mem_filter.mp hv).2
  exact B.edge_inj (hy.symm.trans hy') (hi.symm.trans hj) (hx.symm.trans hx')

open Polygon

lemma no_self [Fintype E] (π : Equiv.Perm E) (A : Finset (Finset E)) (e : E) :
    e ∉ neighbors π A e := fun h => (mem_filter.mp h).2.1 rfl

structure DistinctBatches (f : Frame U q n) (ω : Placement n)
    (C : CycleForm source B.dest) (A : Finset (Finset (Requests L r)))
    (b : Requests L r → Batch) : Prop where
  avoids : ∀ e, b e ≠ ((f.placed ω).inks (source e)).1 ∧ b e ≠ ((f.placed ω).inks (B.dest e)).1
  sides : ∀ e, b e ≠ b (C.next e)
  faces : ∀ t ∈ A, Set.InjOn b t
  shared : ∀ e e', clash B e e' → b e ≠ b e'

lemma choose_batches (f : Frame U q n) (ω : Placement n) (C : CycleForm source B.dest)
    {A : Finset (Finset (Requests L r))} (h : Triangulates C.next A) :
    ∃ b, DistinctBatches f ω C A b := by
  let D := fun e => neighbors C.next A e ∪ univ.filter (clash B e)
  have hs (e e') (hh : e' ∈ D e) : e ∈ D e' := by
    rcases mem_union.mp hh with h | h
    · exact mem_union_left _ (neighbors_symm.mp h)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, clash_symm (mem_filter.mp h).2⟩)
  have hn (e) : e ∉ D e := by
    intro he
    rcases mem_union.mp he with h | h
    · exact no_self _ _ _ h
    · exact (B.edge_adj e).ne (mem_filter.mp h).2.2.1
  have hc (e) : (D e).card ≤ 5 :=
    (card_union_le _ _).trans (Nat.add_le_add (h.neighbor_bound e) (clash_size B e))
  obtain ⟨b, hb, hd⟩ := avoid_seven (fun e => ((f.placed ω).inks (source e)).1)
    (fun e => ((f.placed ω).inks (B.dest e)).1) D hs hn hc univ
  refine ⟨b, fun e => hb e (mem_univ _), ?_, ?_, ?_⟩
  · intro e
    exact hd _ (mem_univ _) _ (mem_univ _) (mem_union_left _ (neighbor_step (C.moved e) A))
  · intro t ht u hu v hv he
    by_contra hn
    exact hd _ (mem_univ _) _ (mem_univ _) (mem_union_left _ (neighbor_face ht hu hv hn _)) he
  · intro e e' he
    exact hd _ (mem_univ _) _ (mem_univ _) (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, he⟩))

end LinearArboricity.Dense.Template
