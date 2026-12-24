import LinearArboricity.ExtensionParity

/-! The two phases of v44 §2.4, Step 5. Start with the graph of all edges
meeting W, color the edges between clusters, then fill their interiors. -/

open scoped Classical
open Finset

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {q d : ℕ} {t η : ℝ}
  {F : Fin q → SimpleGraph V} {C : Finset (Finset V)} {U W : Finset V} {x y : V}

omit [Fintype V] in
theorem cluster_eq_of_common_vertex (hdisj : (C : Set (Finset V)).PairwiseDisjoint id)
    (hU : U ∈ C) (hW : W ∈ C) (hx : x ∈ U) (hx' : x ∈ W) : U = W := by
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hU hW hne) hx hx'

theorem cutSize_outsideClusters (G : SimpleGraph V)
    (hdisj : (C : Set (Finset V)).PairwiseDisjoint id) (hU : U ∈ C) :
    cutSize (outsideClusters G C) U = cutSize G U := by
  refine cutSize_congr fun x hx _ hy => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro W hW hx' hy'
  exact hy ((cluster_eq_of_common_vertex hdisj hW hU hx' hx) ▸ hy')

omit [Fintype V] in
theorem edges_meeting_remainder_le (G : SimpleGraph V) (C : Finset (Finset V)) :
    outsideClusters G {C.biUnion id} ≤ outsideClusters G C := by
  intro x y h
  refine ⟨h.1, fun U hU hx hy => ?_⟩
  exact h.2 _ (mem_singleton_self _) (mem_biUnion.mpr ⟨U, hU, hx⟩)
    (mem_biUnion.mpr ⟨U, hU, hy⟩)

omit [Fintype V] in
private theorem missing_endpoints (hlo : outsideClusters G {C.biUnion id} ≤ H)
    (hxy : (outsideClusters G C).Adj x y) (hn : ¬ H.Adj x y) :
    (∃ U ∈ C, x ∈ U) ∧ (∃ W ∈ C, y ∈ W) := by
  have he : x ∈ C.biUnion id ∧ y ∈ C.biUnion id := by
    by_contra he
    refine hn (hlo ⟨hxy.1, ?_⟩)
    intro A hA hx hy
    obtain rfl := mem_singleton.mp hA
    exact he ⟨hx, hy⟩
  exact ⟨mem_biUnion.mp he.1, mem_biUnion.mp he.2⟩

private theorem update_all_cuts (hdisj : (C : Set (Finset V)).PairwiseDisjoint id)
    (hF : Partitions H F) (hp : ∀ A ∈ C, CrossProgress G H F A d t)
    (hxy : (outsideClusters G C).Adj x y) (hn : ¬ H.Adj x y)
    (hU : U ∈ C) (hx : x ∈ U) (hW : W ∈ C) (hy : y ∈ W)
    {i : Fin q} (hi : AllowedAt F U x d t i) (hj : AllowedAt F W y d t i) :
    ∀ A ∈ C, CrossProgress G (addEdge H x y) (insertColor F i x y) A d t := by
  intro A hA
  by_cases hxa : x ∈ A
  · obtain rfl := cluster_eq_of_common_vertex hdisj hU hA hx hxa
    exact (hp U hU).insert hF hn hx (hxy.2 U hU hx) hi
  by_cases hya : y ∈ A
  · obtain rfl := cluster_eq_of_common_vertex hdisj hW hA hy hya
    have hc : ∀ K : SimpleGraph V, addEdge K x y = addEdge K y x := by
      intro K
      rw [addEdge, Sym2.eq_swap, addEdge]
    have hc' : insertColor F i x y = insertColor F i y x := by
      funext j
      simp only [insertColor, hc]
    rw [hc, hc']
    exact (hp W hW).insert hF (fun h => hn h.symm) hy hxa hj
  exact (hp A hA).outside hxa hya i

/-- Color all missing edges between clusters. The induction parameter is
the number of uncolored edges of the target spanning subgraph. -/
theorem extend_cross_edges {H : SimpleGraph V} {F : Fin q → SimpleGraph V}
    (hdisj : (C : Set (Finset V)).PairwiseDisjoint id)
    (ht : 0 < t) (hb : ∀ A ∈ C, CrossBudget G A d q t)
    (hlo : outsideClusters G {C.biUnion id} ≤ H) (hhi : H ≤ outsideClusters G C)
    (hF : Partitions H F) (hp : ∀ A ∈ C, CrossProgress G H F A d t) :
    ∃ F', Partitions (outsideClusters G C) F' ∧ (∀ i, F i ≤ F' i) ∧
      ∀ A ∈ C, CrossProgress G (outsideClusters G C) F' A d t := by
  by_cases heq : H = outsideClusters G C
  · subst H
    exact ⟨F, hF, fun _ => le_rfl, hp⟩
  obtain ⟨x, y, hxy, hn⟩ : ∃ x y, (outsideClusters G C).Adj x y ∧ ¬ H.Adj x y := by
    by_contra! h
    exact heq (le_antisymm hhi (fun x y => h x y))
  obtain ⟨⟨U, hU, hx⟩, ⟨W, hW, hy⟩⟩ := missing_endpoints hlo hxy hn
  obtain ⟨i, hi, hj⟩ := choose_cross_color hF hhi hU hx hW hy ht hb
  have hold : H ≤ addEdge H x y := le_sup_left
  have hnew : addEdge H x y ≤ outsideClusters G C := by
    intro a b hab
    rcases (addEdge_adj H x y a b).mp hab with h | ⟨h, _⟩
    · exact hhi h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
  have hF' := hF.insertColor i hxy.ne hn hi.1 (le_trans hj.1.le (Nat.zero_le _))
  have hp' := update_all_cuts hdisj hF hp hxy hn hU hx hW hy hi hj
  obtain ⟨F', hpart, he, hc⟩ :=
    extend_cross_edges (H := addEdge H x y) (F := insertColor F i x y)
      hdisj ht hb (hlo.trans hold) hnew hF' hp'
  refine ⟨F', hpart, fun j => le_trans ?_ (he j), hc⟩
  intro a b hab
  exact (insertColor_adj F i x y j a b).mpr (.inl hab)
termination_by (outsideClusters G C).edgeFinset.card - H.edgeFinset.card
decreasing_by
  have hlt : H < addEdge H x y := by
    refine lt_of_le_not_ge hold fun h => hn (h ?_)
    exact (addEdge_adj H x y x y).mpr (.inr ⟨.inl ⟨rfl, rfl⟩, hxy.ne⟩)
  have hlo' := card_lt_card (SimpleGraph.edgeFinset_strict_mono hlt)
  have hhi' := card_le_card (SimpleGraph.edgeFinset_mono hnew)
  omega

/-- Step 5 of §2.4. The only extension input is Theorem 2.2 at fixed
parameters. The starting partition covers precisely the edges meeting W. -/
theorem finish_step5 (hstep : SingleClusterExtension V d q η)
    (hdisj : (C : Set (Finset V)).PairwiseDisjoint id)
    (hG : ∀ U ∈ C, ClusterRequirements G U d η)
    (ht : 0 < t) (heta : t + 1 ≤ η * d) (hb : ∀ U ∈ C, CrossBudget G U d q t)
    (hF : Partitions (outsideClusters G {C.biUnion id}) F)
    (hp : ∀ U ∈ C, CrossProgress G (outsideClusters G {C.biUnion id}) F U d t) :
    ∃ F', Partitions G F' ∧ ∀ i, F i ≤ F' i := by
  obtain ⟨F', hF', he, hp'⟩ :=
    extend_cross_edges hdisj ht hb le_rfl (edges_meeting_remainder_le G C) hF hp
  have hc : ∀ U ∈ C, CutRequirements F' U d η := by
    intro U hU
    obtain ⟨hmax, hodd⟩ := hp' U hU
    refine ⟨fun i => (hmax i).trans heta, ?_⟩
    simpa only [cutSize_outsideClusters G hdisj hU, Nat.sub_self, Nat.sub_zero] using hodd
  obtain ⟨F'', hF'', he'⟩ := extend_clusters hstep hdisj hG hF' hc
  exact ⟨F'', hF'', fun i => (he i).trans (he' i)⟩

end LinearArboricity
