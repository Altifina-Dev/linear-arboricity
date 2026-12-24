import LinearArboricity.WaitingSheet

/-! The two colours on the expanded graph restrict to a pair of
colours on each cost-two group. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Free

variable {V J : Type*} [Fintype V] [Fintype J] {L : J → SimpleGraph V}
    {d K k l m : ℕ} {S : Finset (Sym2 V)} {i j : J} {x y : V}
    {G M : SimpleGraph V} {H : SimpleGraph (J × V)} {B : Finset ↥S}
    {C : Bool → SimpleGraph (J × V)}

def slice (H : SimpleGraph (J × V)) (j : J) := H.comap (Prod.mk j)

def put (H : SimpleGraph (J × V)) (j : J) : slice H j →g H :=
  ⟨Prod.mk j,fun h => h⟩

omit [Fintype J] in
lemma slice_after (he : Transfer.Eligible G M S d) (L : J → SimpleGraph V)
    (j : J) (B : Finset ↥S) :
    slice (after (sheets L) (Sym2.map Prod.snd) B) j = L j \ moved B := by
  ext u v
  change (j = j ∧ (L j).Adj u v) ∧
    ¬ (fromEdgeSet {e : Sym2 (J × V) | e.map Prod.snd ∈ B.image Subtype.val}).Adj (j,u) (j,v)
    ↔ (L j).Adj u v ∧ ¬(moved B).Adj u v
  simp only [true_and]
  refine and_congr_right fun h => not_congr ?_
  rw [moved_adj he]
  change s((j,u),(j,v)) ∈ (fromEdgeSet _).edgeSet ↔ _
  rw [edgeSet_fromEdgeSet]
  have hn : ¬ s((j,u),(j,v)).IsDiag := fun e => h.ne (congrArg Prod.snd (Sym2.mk_isDiag_iff.mp e))
  exact and_iff_left hn |>.trans mem_image

lemma slice_degree (H : SimpleGraph (J × V)) (j : J) (x : V) :
    (slice H j).degree x ≤ H.degree (j,x) := by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  exact card_le_card_of_injOn (Prod.mk j)
    (fun _ h => (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset (slice H j) x _).mp h))
    (fun _ _ _ _ h => congrArg Prod.snd h)

omit [Fintype V] [Fintype J] in
lemma slice_girth (h : Girth H l) (j : J) : Girth (slice H j) l := by
  intro u p hp
  have hi : Function.Injective (put H j) := fun _ _ he => congrArg Prod.snd he
  have hh := h _ (p.map (put H j)) ((Walk.map_isCycle_iff_of_injective hi).mpr hp)
  rwa [Walk.length_map] at hh

lemma slice_children (he : Transfer.Eligible G M S d)
    (h : Children (after (sheets L) (Sym2.map Prod.snd) B) l C) (j : J) :
    Children (L j \ moved B) l (fun c => slice (C c) j) := by
  refine ⟨?_,?_,fun c v => (slice_degree _ _ _).trans (h.degree c _),
    fun c => slice_girth (h.girth c) _⟩
  · rw [← slice_after he,← h.cover]
    rfl
  · apply disjoint_iff.mpr
    ext x y
    change (C false ⊓ C true).Adj (j,x) (j,y) ↔ False
    rw [disjoint_iff.mp h.disjoint]
    rfl

end LinearArboricity.Terminal.Project
