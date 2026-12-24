import LinearArboricity.WaitingSeatPermute

/-! Transfer requests can be indexed on a disjoint union of groups.
The map to the host only needs to be injective on the real edges. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Trace Links

variable {V W I : Type*} [Fintype W] [Fintype I] {G H : SimpleGraph W}
    {d K k l m : ℕ} {S : Finset (Sym2 V)} {φ : Sym2 W → Sym2 V}

omit [Fintype W] in
lemma project {S' : Finset (Sym2 W)} (f : ↥S' ↪ ↥S) {T : I → Finset ↥S'}
    (h : Trails T K d) : Trails (fun i => (T i).map f) K d := by
  refine ⟨fun i => by rw [card_map]; exact h.long i,
    fun i => by rw [card_map]; exact h.upper i,?_⟩
  intro e
  by_cases hh : ∃ a, f a = e
  · obtain ⟨a,rfl⟩ := hh
    refine le_trans (card_le_card ?_) (h.overlap a)
    intro i hi
    obtain ⟨b,hb,hb'⟩ := mem_map.mp (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,f.injective hb' ▸ hb⟩
  · refine (card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)).le.trans (Nat.zero_le _)
    intro i hi
    obtain ⟨b,_,hb⟩ := mem_map.mp (mem_filter.mp hi).2
    exact hh ⟨b,hb⟩

noncomputable def eligible (G : SimpleGraph W) (φ : Sym2 W → Sym2 V) (S : Finset (Sym2 V)) :=
  G.edgeFinset.filter fun e => φ e ∈ S

def projectMap (S : Finset (Sym2 V)) (hi : Set.InjOn φ G.edgeSet) :
    ↥(eligible G φ S) ↪ ↥S where
  toFun e := ⟨φ e.val,(mem_filter.mp e.property).2⟩
  inj' := by
    intro a b h
    exact Subtype.ext (hi (mem_edgeFinset.mp (mem_filter.mp a.property).1)
      (mem_edgeFinset.mp (mem_filter.mp b.property).1) (congrArg Subtype.val h))

noncomputable def after (G : SimpleGraph W) (φ : Sym2 W → Sym2 V) (B : Finset ↥S) :=
  G \ fromEdgeSet {e | φ e ∈ B.image Subtype.val}

omit [Fintype W] in
lemma after_le (G : SimpleGraph W) (φ : Sym2 W → Sym2 V) (B : Finset ↥S) :
    after G φ B ≤ G := sdiff_le

omit [Fintype W] in
lemma gone (G : SimpleGraph W) (φ : Sym2 W → Sym2 V) (B : Finset ↥S) (e : Sym2 W)
    (h : φ e ∈ B.image Subtype.val) : e ∉ (after G φ B).edgeSet := by
  intro he
  rw [after,edgeSet_sdiff] at he
  refine he.2 ?_
  rw [edgeSet_fromEdgeSet]
  exact ⟨h,G.not_isDiag_of_mem_edgeSet he.1⟩

variable {π : Continuation W Bool} {x : W → Bool}

lemma projected_removal (hi : Set.InjOn φ G.edgeSet) (B : Finset ↥S)
    (hb : ∀ i : Codes m (long (G := G) π x m), ∃ e ∈ B,
      e ∈ (eligibleEnds (eligible G φ S) (rep i)).map (projectMap S hi)) :
    ∀ Q : Sequence (after G φ B), Q.len = m → ¬ Q.passage π x := by
  let T := univ.filter fun e => projectMap S hi e ∈ B
  refine removed (after_le G φ B) T ?_ ?_
  · intro e he
    exact gone G φ B _ (mem_image.mpr ⟨_,(mem_filter.mp he).2,rfl⟩)
  · intro i
    obtain ⟨e,he,ht⟩ := hb i
    obtain ⟨f,hf,rfl⟩ := mem_map.mp ht
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,he⟩,hf⟩

end LinearArboricity.Terminal.Project
