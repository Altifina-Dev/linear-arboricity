import LinearArboricity.FullWatchRetain

/-! Identification of the saved pool endpoint sets with the actual
cycle intersections of §12. Real edges and the free graph are
disjoint from the pool of the stage. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Payment

open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join Waiting

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c} {u v : V}

lemma ColorsAt.pool_clear (c : ColorsAt b i s A) (j : b.BodyID) (k : b.Ink i)
    (hp : (b.Q i j.val).Adj u v) : ¬ (c.F k).Adj u v := by
  intro hf
  have he := (s.state j).pools i (by simp [pending]) hp
  have hh := s.ledger.stage s(u,v)
  rw [c.account] at hh
  have hj := count_here s.D j s(u,v)
  have hk := count_here c.F k s(u,v)
  rw [count_eq.mpr (show s(u,v) ∈ (s.D j).edgeSet from he)] at hj
  rw [count_eq.mpr (show s(u,v) ∈ (c.F k).edgeSet from hf)] at hk
  have := count_le b.G s(u,v)
  omega

namespace Route

variable (r : Route z R) {k : b.Ink i} {w : (r.after k).Walk v v}

lemma pool_intersection_edges (j : b.BodyID) (k : b.Ink i) :
    r.pool j k = (r.after k).edgeFinset ∩ (b.Q i j.val).edgeFinset := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    constructor
    · intro he
      refine mem_inter.mpr ⟨r.piece_sub j k he,mem_edgeFinset.mpr ?_⟩
      rw [← c.source.reserve]
      exact (Ports.source r.replace j k (mem_edgeFinset.mp he)).1
    · intro he
      obtain ⟨hh,hp⟩ := mem_inter.mp he
      have ha : (r.after k).Adj x y := mem_edgeFinset.mp hh
      have hq : (b.Q i j.val).Adj x y := mem_edgeFinset.mp hp
      rcases ha with ho|⟨l,_,hl⟩
      · exact (c.pool_clear j k hq ho).elim
      have hd : (s.D l).Adj x y :=
        ((r.joins.source l k).trans (c.frame.left_over z.paid l) hl).1
      have h : l = j := Subtype.ext (b.prepared.bundle.family.unique _ l.property
        _ j.property x y ((s.state l).sub hd) (b.pools.sub _ _ j.property hq))
      subst l
      rcases hl with h|h
      · rw [← c.source.reserve] at hq
        exact (separate_edges c j x y (r.stage.first_le r.post j k h) hq).elim
      · exact mem_edgeFinset.mpr h

theorem cycle_pool (hw : w.IsCycle)
    (hp : ∃ x : Port r.P R k, (r.after k).Reachable v (siteOf r.P R k x))
    {j : b.BodyID} (hj : j ∈ r.labels k v) :
    w.edges.toFinset ∩ (b.Q i j.val).edgeFinset = r.pool j k := by
  apply Subset.antisymm
  · rw [r.pool_intersection_edges]
    exact inter_subset_inter (Clean.walk_sub w) (Subset.refl _)
  · intro e he
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr (r.pool_on hw hp hj _ he),
      (mem_inter.mp (r.pool_intersection_edges j k ▸ he)).2⟩

theorem cycle_ends (hw : w.IsCycle)
    (hp : ∃ x : Port r.P R k, (r.after k).Reachable v (siteOf r.P R k x))
    {j : b.BodyID} (hj : j ∈ r.labels k v) :
    pathEnds (w.edges.toFinset ∩ (b.Q i j.val).edgeFinset) ∈ r.watched := by
  rw [r.cycle_pool hw hp hj]
  exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩)

end Route
end LinearArboricity.Payment
