import LinearArboricity.WaitingReserveDesired
import LinearArboricity.WaitingDirectionBound

/-! The activation test for one family runs over vertices with a
positive number of tags. A zero score never leads to a reservation. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} [Fintype I] {G : SimpleGraph V} {k d K c : ℕ} {task : J → Task V k}
    {limit q t low η : ℝ} {L : W → SimpleGraph V} {tags : J → W → V → Finset I}
    {loc : I → W × V} {i : W} {B : Finset J} {v : V}

noncomputable def exitsAlong (L : W → SimpleGraph V) (tags : J → W → V → Finset I)
    (d : ℕ) (B : Finset J) (i : W) (v : V) :=
  directions (L i) (present tags i B) (window d) v

noncomputable def reward (L : W → SimpleGraph V) (tags : J → W → V → Finset I)
    (d c : ℕ) (B : Finset J) (i : W) (v : V) :=
  Terminal.score c (marked tags B i v).card (exitsAlong L tags d B i v).card

noncomputable def initial (tags : J → W → V → Finset I) (a : Query W G task d limit) :=
  (present tags a.1 (selected a)).image (Prod.mk a.1)

noncomputable def valueAt (L : W → SimpleGraph V) (tags : J → W → V → Finset I)
    (c : ℕ) (a : Query W G task d limit) (x : W × V) : ℝ :=
  reward L tags d c (selected a) a.1 x.2

omit [Fintype W] [Fintype J] [Fintype I] in
lemma present_iff : v ∈ present tags i B ↔ 0 < (marked tags B i v).card := by
  rw [card_pos]
  constructor
  · intro h
    obtain ⟨j,hj,e,he⟩ := (mem_filter.mp h).2
    exact ⟨e,mem_biUnion.mpr ⟨j,hj,he⟩⟩
  · rintro ⟨e,he⟩
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp he
    exact mem_filter.mpr ⟨mem_univ _,j,hj,e,he⟩

omit [Fintype W] [Fintype I] in
lemma present_sub {a : ℝ} (h : Room tags task a) (i : W) (B : Finset J) :
    present tags i B ⊆ grounds task B := by
  intro v hv
  obtain ⟨j,hj,hv⟩ := (mem_filter.mp hv).2
  refine mem_biUnion.mpr ⟨j,hj,?_⟩
  exact by_contra fun hn => hv.ne_empty (h.tags _ _ _ hn)

omit [Fintype W] [Fintype J] [Fintype I] [Fintype V] in
lemma marked_count (h : Distinct tags) :
    (marked tags B i v).card = ∑ j ∈ B, (tags j i v).card := by
  apply card_biUnion
  intro j _ l _ hn
  exact disjoint_left.mpr fun e he he' => hn (h _ _ _ _ _ _ _ he he').1

omit [Fintype W] [Fintype J] [Fintype V] in
lemma marked_sub (h : ∀ j i v e, e ∈ tags j i v → loc e = (i,v)) :
    marked tags B i v ⊆ pile loc (i,v) := by
  intro e he
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
  exact pile_mem.mpr (h _ _ _ _ hj)

omit [Fintype I] [Fintype J] in
lemma exits_sub (L : W → SimpleGraph V) (tags : J → W → V → Finset I)
    (d : ℕ) (B : Finset J) (i : W) (v : V) :
    (exitsAlong L tags d B i v).image (Prod.mk i) ⊆ (sheets L).neighborFinset (i,v) := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨_,_,ha,_⟩ := (mem_filter.mp hu).2
  exact (mem_neighborFinset _ _ _).mpr ⟨rfl,ha⟩

end LinearArboricity.Terminal.Project
