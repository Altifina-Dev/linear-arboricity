import LinearArboricity.WaitingSeatBounds

/-! Each of the two colours uses one position in each pair. The
child degrees count both real edges and tags, leaving unused
positions as vacancies. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free.Slots
open Links Trace

universe u

variable {V A : Type u} {I : Type*} [Fintype V] {G : SimpleGraph V} {s : Sym2 V → Bool}
    {S : Slots G s} {y : V → Bool} {pos : I → Position V A}
    {label : Piece V A → Label (Piece V A)} {sign : Piece V A → Bool}

omit [Fintype V] in
lemma assigned (S : Slots G s) (y : V → Bool) (label : Piece V A → Label (Piece V A))
    (sign : Piece V A → Bool) (x : Label (Piece V A) → Bool) (c : Bool) (a : Seat V A) :
    ∃ b, ∀ b', S.colour y label sign x (a,b') = c ↔ b' = b := by
  exact (show ∀ x z c : Bool, ∃ b, ∀ b', (x == (z == b')) = c ↔ b' = b by decide)
    (x (label (S.key y a))) (sign (S.key y a)) c

lemma capacity (T : Finset I) (v : V)
    (hi : Function.Injective pos) (hf : ∀ i, S.MateFree y (pos i))
    (hv : ∀ i ∈ T, ∃ b, (pos i).1 = .inl (v,b))
    (x : Label (Piece V A) → Bool) (c : Bool) :
    ((S.fragmentBoard y label sign).graph x c).degree v +
      (T.filter fun i => S.colour y label sign x (pos i) = c).card ≤ 2 := by
  let L := ((S.fragmentBoard y label sign).graph x c).neighborFinset v
  let R := T.filter fun i => S.colour y label sign x (pos i) = c
  have he (u) (hu : u ∈ L) : G.Adj v u ∧ S.colour y label sign x (S.realPos y A v u) = c := by
    have ha := (mem_neighborFinset _ _ _).mp hu
    exact ⟨ha.1,(real_iff S y label sign x c ha.1).mp ha⟩
  have hL : Set.InjOn (S.realPos y A v) ↑L := by
    intro u hu w hw h
    exact S.single (he u hu).1 (he w hw).1 (congrArg Prod.snd
      (Sum.inl.inj (congrArg Prod.fst h))) (congrArg Prod.snd h)
  have hd : Disjoint (L.image (S.realPos y A v)) (R.image pos) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨i,_,hh⟩ := mem_image.mp hz'
    exact hf _ _ _ (he u hu).1 hh.symm
  choose b hb using S.assigned y label sign x c
  let F : Bool → Position V A := fun t => (Sum.inl (v,t),b (.inl (v,t)))
  have ht (p : Position V A) (h : ∃ t, p.1 = .inl (v,t)) (hc : S.colour y label sign x p = c) :
      p ∈ univ.image F := by
    obtain ⟨t,ht⟩ := h
    obtain ⟨a,u⟩ := p
    change a = .inl (v,t) at ht
    subst a
    exact mem_image.mpr ⟨t,mem_univ _,Prod.ext rfl ((hb _ _).mp hc).symm⟩
  have hu : L.image (S.realPos y A v) ∪ R.image pos ⊆ univ.image F := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact ht _ ⟨_,rfl⟩ (he u hu).2
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact ht _ (hv _ (mem_filter.mp hi).1) (mem_filter.mp hi).2
  have hh := (card_le_card hu).trans card_image_le
  rw [card_union_of_disjoint hd,card_image_of_injOn hL,card_image_of_injective _ hi,
    card_univ,Fintype.card_bool] at hh
  exact hh

end LinearArboricity.Terminal.Free.Slots
