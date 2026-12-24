import LinearArboricity.WaitingLinks

/-! A small edge set in the ordinary graph admits an orientation
with distinct tails, by the spanning-forest construction. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open Directions

variable {V : Type*} {G H : SimpleGraph V} {h : ℕ} {R F : Finset (Sym2 V)}

lemma sub_edges (h : H ≤ G) {u v : V} (p : H.Walk u v) : (p.mapLe h).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ p ih =>
    rw [Walk.edges_cons]
    exact congrArg (List.cons _) ih

lemma all_spanned [Fintype V] (hg : Girth G h) (hs : ∀ e ∈ R, e ∈ G.edgeSet)
    (hr : R.card ≤ h) (hf : F ⊆ R)
    {g : Sym2 V → Bool → V} (he : ∀ e, s(g e false,g e true) = e)
    {b : Sym2 V → Bool} (ha : Spans g R ∅ univ F b) :
    R ⊆ F := by
  intro e hR
  by_contra hn
  let K := fromEdgeSet (F : Set (Sym2 V))
  have hk (u v) : K.Adj u v ↔ s(u,v) ∈ F := by
    change s(u,v) ∈ K.edgeSet ↔ _
    rw [show K = _ from rfl, edgeSet_fromEdgeSet]
    exact ⟨fun h => h.1,fun h => ⟨h,G.not_isDiag_of_mem_edgeSet (hs _ (hf h))⟩⟩
  have hsub : K ≤ G := fun u v h => hs s(u,v) (hf ((hk u v).mp h))
  have ht (z) (hz : z ∈ F) : OnSide g (K.Reachable (g e true)) z := by
    have hu : K.Adj (g z false) (g z true) := (hk _ _).mpr (by rwa [he])
    exact ⟨fun h => h.trans hu.reachable, fun h => h.trans hu.symm.reachable⟩
  have hc := ha.covers (K.Reachable (g e true)) (by simp [Same]) ht e hR (by simp) (by simp)
  obtain ⟨p,hp⟩ := (show K.Reachable (g e true) (g e false) from
    hc.mpr Reachable.rfl).exists_isPath
  have ha' : G.Adj (g e false) (g e true) := by
    change s(g e false,g e true) ∈ G.edgeSet
    rw [he]
    exact hs e hR
  have hh : p.edges.toFinset ⊆ F := by
    intro f hh
    have hu : f ∈ K.edgeSet := p.edges_subset_edgeSet (List.mem_toFinset.mp hh)
    unfold K at hu
    rw [edgeSet_fromEdgeSet] at hu
    exact hu.1
  have hl := card_le_card hh
  rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,Walk.length_edges] at hl
  have hc' : (Walk.cons ha' (p.mapLe hsub)).IsCycle := by
    refine (Walk.cons_isCycle_iff _ _).mpr ⟨hp.mapLe hsub,?_⟩
    rw [sub_edges,he]
    exact fun h => hn (hh (List.mem_toFinset.mpr h))
  have hd := hg _ _ hc'
  rw [Walk.length_cons,← Walk.length_edges,sub_edges,Walk.length_edges] at hd
  have hlt : F.card < R.card := card_lt_card ⟨hf,fun h => hn (h hR)⟩
  omega

theorem orient [Fintype V] (hg : Girth G h) (hs : ∀ e ∈ R, e ∈ G.edgeSet)
    (hr : R.card ≤ h) :
    ∃ a c : Sym2 V → V, (∀ e, s(a e,c e) = e) ∧ Set.InjOn a R := by
  have he (e : Sym2 V) : ∃ f : Bool → V, s(f false,f true) = e := by
    induction e using Sym2.inductionOn with
    | _ v w => exact ⟨fun b => if b then w else v,rfl⟩
  choose g he using he
  obtain ⟨F,b,ha⟩ := span g R ∅ univ (by simp)
  have he' := all_spanned hg hs hr ha.subset he ha
  refine ⟨fun e => g e (b e),fun e => g e (!b e),?_,
    fun i hi j hj => ha.unique _ (he' hi) _ (he' hj)⟩
  intro e
  change s(g e (b e),g e (!b e)) = e
  cases b e
  · exact he e
  · exact Sym2.eq_swap.trans (he e)

end LinearArboricity.Terminal
