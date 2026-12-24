import LinearArboricity.WaitingOrient

/-! Build the short-return test for a segment in the ordinary graph. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open Directions

variable {V A : Type*} {G : SimpleGraph V} {h : ℕ} {R : Finset (Sym2 V)}
    {large : V → Prop} {T : SegmentTest V h} {a : Sym2 V → V}

structure Oriented (large : V → Prop) (R : Finset (Sym2 V))
    (T : SegmentTest V h) (a : Sym2 V → V) : Prop where
  inj : Set.InjOn a R
  ends : ∀ u v, s(u,v) ∈ R → u ∈ T.ends ∧ v ∈ T.ends
  starts : ∀ v ∈ T.starts, large v
  direction : ∀ u v, s(u,v) ∈ R →
    (a s(u,v) = u ∧ (large u → u ∈ T.starts ∧ T.other u = v)) ∨
    (a s(u,v) = v ∧ (large v → v ∈ T.starts ∧ T.other v = u))

theorem oriented_test [Fintype V] (hg : Girth G h) (hs : ∀ e ∈ R, e ∈ G.edgeSet)
    (hr : R.card ≤ h) (large : V → Prop) :
    ∃ (T : SegmentTest V h) (a : Sym2 V → V), Oriented large R T a := by
  obtain ⟨a,c,he,ha⟩ := orient hg hs hr
  let other (v : V) := if hv : ∃ e ∈ R, a e = v then c hv.choose else v
  have hc (e) (hx : e ∈ R) : other (a e) = c e := by
    have hu : ∃ j ∈ R, a j = a e := ⟨e,hx,rfl⟩
    unfold other
    rw [dif_pos hu,ha hu.choose_spec.1 hx hu.choose_spec.2]
  let T : SegmentTest V h :=
    ⟨R.image a ∪ R.image c,(R.image a).filter large,other,
      fun _ hv => mem_union_left _ (mem_filter.mp hv).1,
      (card_union_le _ _).trans (by
        rw [two_mul]
        exact Nat.add_le_add (card_image_le.trans hr) (card_image_le.trans hr)),
      (card_filter_le _ _).trans (card_image_le.trans hr)⟩
  have hh (e) (hx : e ∈ R) :
      a e ∈ T.ends ∧ c e ∈ T.ends ∧ (large (a e) → a e ∈ T.starts ∧ T.other (a e) = c e) :=
    ⟨mem_union_left _ (mem_image_of_mem a hx),mem_union_right _ (mem_image_of_mem c hx),
      fun h => ⟨mem_filter.mpr ⟨mem_image_of_mem a hx,h⟩,hc e hx⟩⟩
  refine ⟨T,a,ha,?_,fun _ hv => (mem_filter.mp hv).2,?_⟩
  · intro u v hv
    have ht := hh _ hv
    rcases Sym2.eq_iff.mp (he s(u,v)) with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2] at ht
      exact ⟨ht.1,ht.2.1⟩
    · rw [h1,h2] at ht
      exact ⟨ht.2.1,ht.1⟩
  · intro u v hv
    have ht := (hh _ hv).2.2
    rcases Sym2.eq_iff.mp (he s(u,v)) with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2] at ht
      exact .inl ⟨h1,ht⟩
    · rw [h1,h2] at ht
      exact .inr ⟨h1,ht⟩

end LinearArboricity.Terminal
