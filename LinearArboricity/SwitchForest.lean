import LinearArboricity.Compression

/-!
# Acyclicity under a switch

A switch changes only the degrees at u and v, and preserves their sum.
If u and v are connected both before and after the switch, the components
are unchanged. Each tree component therefore retains its edge count.
When the two vertices are initially disconnected we add a temporary bridge.
-/

open scoped Classical
open Finset SimpleGraph

namespace LinearArboricity

universe u

variable {V : Type u} {G H : SimpleGraph V} {u v x y : V} {P : V → Prop}

private theorem lift_walk (C : G.ConnectedComponent) (p : G.Walk x y)
    (hx : x ∈ C.supp) (hy : y ∈ C.supp) :
    ∃ q : C.toSimpleGraph.Walk ⟨x, hx⟩ ⟨y, hy⟩, q.map C.toSimpleGraph_hom = p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c hab p ih =>
    have hb := (C.mem_supp_congr_adj hab).mp hx
    obtain ⟨q, hq⟩ := ih hb hy
    refine ⟨.cons (show C.toSimpleGraph.Adj ⟨a, hx⟩ ⟨b, hb⟩ from hab) q, ?_⟩
    rw [Walk.map_cons, hq]

theorem acyclic_of_tree_components (h : ∀ x, (G.connectedComponentMk x).toSimpleGraph.IsTree) :
    G.IsAcyclic := by
  intro x p hp
  let C := G.connectedComponentMk x
  obtain ⟨q, hq⟩ := lift_walk C p rfl rfl
  apply (h x).IsAcyclic q
  exact (Walk.map_isCycle_iff_of_injective (f := C.toSimpleGraph_hom)
    (by simp [ConnectedComponent.toSimpleGraph_hom])).mp (hq.symm ▸ hp)

theorem switched_twice (G : SimpleGraph V) (hu : ¬ P u) (hv : ¬ P v) :
    switched (switched G u v P) u v P = G := by
  have inv (z) : P (Equiv.swap u v z) ↔ P z := by
    by_cases h : z = u
    · simp [h, hu, hv]
    by_cases h' : z = v
    · simp [h', hu, hv]
    simp [Equiv.swap_apply_of_ne_of_ne h h']
  ext a b
  by_cases ha : P a <;> by_cases hb : P b <;> simp [switched, inv, ha, hb]

theorem reachable_of_switched (hc : G.Reachable u v) (hr : (switched G u v P).Reachable x y) :
    G.Reachable x y := by
  have step (a b) : G.Reachable a (if P b then Equiv.swap u v a else a) := by
    split
    · by_cases ha : a = u
      · simpa [ha] using hc
      by_cases ha' : a = v
      · simpa [ha'] using hc.symm
      rw [Equiv.swap_apply_of_ne_of_ne ha ha']
    · exact .rfl
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact .rfl
  | @cons a b c hab p ih =>
    exact ((step a b).trans (Adj.reachable hab)).trans ((step b a).symm.trans ih)

variable [Fintype V]

private theorem component_isTree_iff_sum (C : G.ConnectedComponent) :
    C.toSimpleGraph.IsTree ↔
      (∑ w ∈ C.supp.toFinset, G.degree w) + 2 = 2 * C.supp.toFinset.card := by
  have hdeg (w : C) : C.toSimpleGraph.degree w = G.degree w.val :=
    degree_induce_of_neighborSet_subset (v := w)
      (fun _ hw ↦ (C.mem_supp_congr_adj hw).mp w.property)
  have heq : ∑ w ∈ C.supp.toFinset, G.degree w = 2 * C.toSimpleGraph.edgeFinset.card := by
    rw [← C.toSimpleGraph.sum_degrees_eq_twice_card_edges,
      sum_subtype _ (fun w ↦ Set.mem_toFinset (s := C.supp) (a := w))]
    exact sum_congr rfl fun w _ ↦ (hdeg w).symm
  rw [heq, Set.toFinset_card C.supp, isTree_iff_connected_and_card,
    and_iff_right C.connected_toSimpleGraph, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  change C.toSimpleGraph.edgeFinset.card + 1 = Fintype.card C ↔
    2 * C.toSimpleGraph.edgeFinset.card + 2 = 2 * Fintype.card C
  omega

theorem switched_degree_sum (G : SimpleGraph V) (hu : ¬ P u) (hv : ¬ P v) :
    (switched G u v P).degree u + (switched G u v P).degree v = G.degree u + G.degree v := by
  have heq (K : SimpleGraph V) (x : V) : K.degree x = degIn K univ x := by
    simp [degIn]
  simp_rw [heq, degIn_as_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun w _ ↦ ?_
  by_cases hw : P w <;> simp [SimpleGraph.adj_comm _ w, switched_adj_left hu,
    switched_adj_right hv, hw, add_comm]

theorem acyclic_switched_connected (ha : G.IsAcyclic) (hne : u ≠ v)
    (hu : ¬ P u) (hv : ¬ P v) (hc : G.Reachable u v)
    (hc' : (switched G u v P).Reachable u v) : (switched G u v P).IsAcyclic := by
  let K := switched G u v P
  apply acyclic_of_tree_components
  intro x
  let C := G.connectedComponentMk x
  let D := K.connectedComponentMk x
  have heq : D.supp = C.supp := by
    ext y
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff]
    change K.connectedComponentMk y = K.connectedComponentMk x ↔
      G.connectedComponentMk y = G.connectedComponentMk x
    rw [ConnectedComponent.eq, ConnectedComponent.eq]
    exact ⟨reachable_of_switched hc, fun h ↦ reachable_of_switched hc'
      (by rw [switched_twice G hu hv]; exact h)⟩
  have hmem : u ∈ C.supp.toFinset ↔ v ∈ C.supp.toFinset := by
    simp only [Set.mem_toFinset, ConnectedComponent.mem_supp_iff, ConnectedComponent.sound hc]
  have hsum : ∑ w ∈ C.supp.toFinset, K.degree w = ∑ w ∈ C.supp.toFinset, G.degree w := by
    by_cases hm : u ∈ C.supp.toFinset
    · have hsub : ({u, v} : Finset V) ⊆ C.supp.toFinset := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact hm
        · exact mem_singleton.mp hw ▸ hmem.mp hm
      rw [← sum_sdiff hsub, ← sum_sdiff (f := fun x ↦ G.degree x) hsub]
      congr 1
      · exact sum_congr rfl fun w hw ↦
          (switched_agrees G u v P).degree w (mem_sdiff.mp hw).2
      · simpa [hne] using switched_degree_sum G hu hv
    · refine sum_congr rfl fun w hw ↦ switched_degree_outside ?_ ?_
      · exact fun h ↦ hm (h ▸ hw)
      · exact fun h ↦ hm (hmem.mpr (h ▸ hw))
  apply (component_isTree_iff_sum D).mpr
  rw [heq, hsum]
  exact (component_isTree_iff_sum C).mp (ha.isTree_connectedComponent C)

/-- If u and v start in different components then any choice of switches
is allowed for acyclicity. The temporary edge uv is a bridge before the
switch and is retained throughout. -/
theorem acyclic_switched_disconnected (ha : G.IsAcyclic) (hne : u ≠ v)
    (hu : ¬ P u) (hv : ¬ P v) (hc : ¬ G.Reachable u v) : (switched G u v P).IsAcyclic := by
  have ha' := acyclic_addEdge ha hc
  have hxy : (addEdge G u v).Adj u v :=
    (addEdge_adj G u v u v).mpr (.inr ⟨.inl ⟨rfl, rfl⟩, hne⟩)
  have hxy' : (switched (addEdge G u v) u v P).Adj u v := by
    rw [switched_adj_left hu, if_neg hv]
    exact hxy
  have hgood := acyclic_switched_connected ha' hne hu hv hxy.reachable hxy'.reachable
  apply hgood.anti
  intro a b hab
  exact Or.inl hab

omit [Fintype V] in
private theorem switched_reachable_interior (p : G.Walk x y)
    (hu : u ∉ p.support) (hv : v ∉ p.support) : (switched G u v P).Reachable x y := by
  induction p with
  | nil => exact .rfl
  | @cons a b c hab q ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hu hv
    have hbu : b ≠ u := fun h ↦ hu.2 (h ▸ q.start_mem_support)
    have hbv : b ≠ v := fun h ↦ hv.2 (h ▸ q.start_mem_support)
    have h : (switched G u v P).Adj a b :=
      (switched_adj_both (Ne.symm hu.1) (Ne.symm hv.1) hbu hbv).mpr hab
    exact h.reachable.trans (ih hu.2 hv.2)

omit [Fintype V] in
/-- The first and last edges of a path from u to v form one prescribed
pair. Switching both or neither preserves the connection. -/
theorem exists_path_pair (hne : u ≠ v) (hn : ¬ G.Adj u v) (hc : G.Reachable u v) :
    ∃ a b, G.Adj u a ∧ G.Adj v b ∧
      ∀ P : V → Prop, ¬ P u → ¬ P v → (P a ↔ P b) → (switched G u v P).Reachable u v := by
  obtain ⟨p, hp⟩ := hc.exists_isPath
  have hpne := Walk.not_nil_of_ne (p := p) hne
  let a := p.snd
  have ha : G.Adj u a := p.adj_snd hpne
  have htail : p.tail.IsPath ∧ u ∉ p.tail.support :=
    (Walk.cons_isPath_iff _ _).mp (by rwa [p.cons_tail_eq hpne])
  let q := p.tail.reverse
  have hqne : ¬ q.Nil := Walk.not_nil_of_ne (fun h ↦ hn (h ▸ ha))
  let b := q.snd
  have hb : G.Adj v b := q.adj_snd hqne
  have hq : q.tail.IsPath ∧ v ∉ q.tail.support :=
    (Walk.cons_isPath_iff _ _).mp (by rw [q.cons_tail_eq hqne]; exact htail.1.reverse)
  have hmiss : u ∉ q.support := by simp [q, htail.2]
  rw [← q.cons_tail_eq hqne, Walk.support_cons, List.mem_cons, not_or] at hmiss
  refine ⟨a, b, ha, hb, fun P hu hv hpair ↦ ?_⟩
  have hmid : (switched G u v P).Reachable b a :=
    switched_reachable_interior q.tail hmiss.2 hq.2
  by_cases h : P a
  · have hb' : (switched G u v P).Adj u b := by
      rwa [switched_adj_left hu, if_pos (hpair.mp h)]
    have ha' : (switched G u v P).Adj v a := by
      rwa [switched_adj_right hv, if_pos h]
    exact hb'.reachable.trans (hmid.trans ha'.symm.reachable)
  · have ha' : (switched G u v P).Adj u a := by
      rwa [switched_adj_left hu, if_neg h]
    have hb' : (switched G u v P).Adj v b := by
      rwa [switched_adj_right hv, if_neg (mt hpair.mpr h)]
    exact ha'.reachable.trans (hmid.symm.trans hb'.symm.reachable)

end LinearArboricity
