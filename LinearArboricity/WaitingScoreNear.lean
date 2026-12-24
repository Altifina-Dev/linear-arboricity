import LinearArboricity.WaitingScoreTerminal

/-! A single graph on the bodies can be used for connectivity in all
groups of a stage. Take distances in the containing real graph. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Outlet Directions

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} {tags : J → W → V → Finset I} {z : I → Bool}
    {L : W → SimpleGraph V} {G H : SimpleGraph V} {k d : ℕ} {task : J → Task V k}
    {order : W × Bool ≃ Fin k} {C : W → Bool → SimpleGraph V}

noncomputable def near (G : SimpleGraph V) (task : J → Task V k) (d : ℕ) (j : J) :=
  (verts (task j).J).biUnion fun v =>
    (ball G v (window d)).biUnion fun w => univ.filter fun l => w ∈ verts (task l).J

noncomputable def colorGraph (C : W → Bool → SimpleGraph V) (order : W × Bool ≃ Fin k) (c : Fin k) :=
  C (order.symm c).1 (order.symm c).2

noncomputable def actual (task : J → Task V k) (tags : J → W → V → Finset I)
    (order : W × Bool ≃ Fin k) (z : I → Bool) (j : J) :=
  (retag task tags order z j).tag

omit [Fintype V] [Fintype J] [Fintype W] in
lemma actual_pos {j : J} {c : Fin k} {v : V} (h : 0 < actual task tags order z j c v) :
    (tags j (order.symm c).1 v).Nonempty :=
  (card_pos.mp h).mono (filter_subset _ _)

omit [Fintype W] in
lemma covers_near (h : Room tags task 2) (hs : ∀ i c, C i c ≤ G)
    (z : I → Bool) (order : W × Bool ≃ Fin k) (c : Fin k) :
    Outlet.Covers (near G task d) (colorGraph C order) (actual task tags order z) c d := by
  intro i l v u hv hu p hp
  have he (j w) (hc : 0 < actual task tags order z j c w) : w ∈ verts (task j).J := by
    by_contra hn
    exact (actual_pos hc).ne_empty (h.tags _ _ _ hn)
  have hh : colorGraph C order c ≤ G := hs _ _
  have hx : u ∈ ball G v (window d) := by
    refine mem_filter.mpr ⟨mem_univ _,p.mapLe hh,?_⟩
    rwa [← Walk.length_edges,sub_edges,Walk.length_edges]
  exact mem_biUnion.mpr ⟨v,he i v hv,mem_biUnion.mpr ⟨u,hx,
    mem_filter.mpr ⟨mem_univ l,he l u hu⟩⟩⟩

omit [Fintype V] in
lemma returning_mono {R S : Finset V} {v u : V} {n : ℕ}
    (h : Returning H R n v u) (hh : H ≤ G) (hr : R ⊆ S) :
    Returning G S n v u := by
  obtain ⟨w,hw,ha,p,hp,hl⟩ := h
  exact ⟨w,hr hw,hh ha,p.mapLe hh,hp.mapLe hh,by
    change ((Walk.cons ha p).mapLe hh).length ≤ n
    rwa [← Walk.length_edges,sub_edges,Walk.length_edges]⟩

noncomputable def present (tags : J → W → V → Finset I) (i : W) (U : Finset J) :=
  univ.filter fun v => ∃ j ∈ U, (tags j i v).Nonempty

omit [Fintype J] [Fintype W] in
lemma occupied_sub {U : Finset J} {c : Fin k} :
    Outlet.occupied (actual task tags order z) c U ⊆ present tags (order.symm c).1 U := by
  intro v hv
  obtain ⟨_,hv⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hn
  have he : ∑ j ∈ U, actual task tags order z j c v = 0 :=
    sum_eq_zero fun j hj => Nat.eq_zero_of_not_pos fun h => hn ⟨j,hj,actual_pos h⟩
  exact hv.ne' he

omit [Fintype W] [Fintype J] [Fintype V] in
lemma family_count (hu : Distinct tags) (U : Finset J) (i : W) (v : V) (b : Bool)
    (z : I → Bool) :
    (((U.biUnion fun j => tags j i v).filter fun e => z e = b).card) =
      ∑ j ∈ U, ((tags j i v).filter fun e => z e = b).card := by
  let R (j) := (tags j i v).filter fun e => z e = b
  have hh : (↑U : Set J).PairwiseDisjoint R := by
    intro j _ l _ hn
    exact disjoint_left.mpr fun e he he' =>
      hn (hu _ _ _ _ _ _ _ (mem_filter.mp he).1 (mem_filter.mp he').1).1
  rw [← card_biUnion hh]
  congr 1
  ext e
  simp [R]
  aesop

end LinearArboricity.Terminal.Project
