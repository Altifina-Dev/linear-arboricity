import LinearArboricity.WaitingPrune

/-! Cover returning directions with one short witness path per direction. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Directions
open Body

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {s d : ℕ} {S : Finset V}
    {x y z : V}

lemma interior (p : G.Walk y z) (hp : p.IsPath) (hx : x ∈ p.support)
    (hy : x ≠ y) (hz : x ≠ z) (hh : ∀ e ∈ p.edges, e ∈ H.edgeSet) : 2 ≤ H.degree x := by
  induction p with
  | nil => exact False.elim (hy (by simpa using hx))
  | @cons u v w h p ih =>
    obtain ⟨hp,hu⟩ := (Walk.cons_isPath_iff _ _).mp hp
    have hs : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e he => hh e (by simp [he])
    by_cases h1 : x = v
    · subst v
      cases p with
      | nil => exact False.elim (hz rfl)
      | @cons _ y _ h' q =>
        have hx1 : H.Adj u x := hh s(u,x) (by simp)
        have hx2 : H.Adj x y := hs s(x,y) (by simp)
        have hyn : u ≠ y := by
          intro h'
          subst y
          simp at hu
        have hu' := (mem_neighborFinset _ _ _).mpr hx1.symm
        have hy' := (mem_neighborFinset _ _ _).mpr hx2
        by_contra! hle
        exact hyn (card_le_one.mp (show (H.neighborFinset x).card ≤ 1 from
          Nat.le_of_lt_succ hle) _ hu' _ hy')
    · have hxx : x ∈ p.support := (List.mem_cons.mp hx).resolve_left hy
      exact ih hp hxx h1 hz hs

def Returning (G : SimpleGraph V) (S : Finset V) (s : ℕ) (x y : V) :=
  ∃ z ∈ S, ∃ h : G.Adj x y, ∃ p : G.Walk y z,
    (Walk.cons h p).IsPath ∧ (Walk.cons h p).length ≤ s

noncomputable def directions (G : SimpleGraph V) (S : Finset V) (s : ℕ) (x : V) :=
  univ.filter (Returning G S s x)

structure Witness (G : SimpleGraph V) (S : Finset V) (s : ℕ) (a : V × V) where
  start : a.1 ∈ S
  last : V
  finish : last ∈ S
  edge : G.Adj a.1 a.2
  rest : G.Walk a.2 last
  simple : (Walk.cons edge rest).IsPath
  short : (Walk.cons edge rest).length ≤ s

noncomputable def records (G : SimpleGraph V) (S : Finset V) (s : ℕ) :=
  S.biUnion fun x => (directions G S s x).image (Prod.mk x)

lemma records_card (G : SimpleGraph V) (S : Finset V) (s : ℕ) :
    (records G S s).card = ∑ x ∈ S, (directions G S s x).card := by
  unfold records
  rw [card_biUnion]
  · exact sum_congr rfl fun x _ => card_image_of_injective _ fun _ _ he =>
      congrArg Prod.snd he
  · intro x _ y _ hne
    refine disjoint_left.mpr ?_
    intro z hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,he⟩ := mem_image.mp hy
    exact hne (congrArg Prod.fst he).symm

lemma records_witness (i : ↥(records G S s)) : Nonempty (Witness G S s i.val) := by
  obtain ⟨x,hx,he⟩ := mem_biUnion.mp i.property
  obtain ⟨y,hy,hxy⟩ := mem_image.mp he
  obtain ⟨z,hz,h,p,hp,hs⟩ := (mem_filter.mp hy).2
  rw [← hxy]
  exact ⟨⟨hx,z,hz,h,p,hp,hs⟩⟩

noncomputable def Witness.walk {a : V × V} (w : Witness G S s a) :=
  Walk.cons w.edge w.rest

variable (f : ∀ i : ↥(records G S s), Witness G S s i.val)

noncomputable def routes := univ.biUnion fun i => (f i).walk.edges.toFinset

noncomputable def carrier := fromEdgeSet ((routes f) : Set (Sym2 V))

lemma routes_sub (e : Sym2 V) (he : e ∈ routes f) : e ∈ G.edgeSet := by
  obtain ⟨i,_,hh⟩ := mem_biUnion.mp he
  exact (f i).walk.edges_subset_edgeSet (List.mem_toFinset.mp hh)

lemma carrier_mem (e : Sym2 V) : e ∈ (carrier f).edgeSet ↔ e ∈ routes f := by
  rw [carrier,edgeSet_fromEdgeSet]
  exact ⟨fun h => h.1,fun h => ⟨h,G.not_isDiag_of_mem_edgeSet (routes_sub _ _ h)⟩⟩

lemma carrier_sub : carrier f ≤ G :=
  fun x y he => routes_sub f s(x,y) ((carrier_mem f s(x,y)).mp he)

lemma route_mem (i : ↥(records G S s)) (e) (he : e ∈ (f i).walk.edges) :
    e ∈ (carrier f).edgeSet :=
  (carrier_mem f _).mpr (mem_biUnion.mpr ⟨i,mem_univ _, List.mem_toFinset.mpr he⟩)

end LinearArboricity.Terminal.Directions
