import LinearArboricity.CutTransferWalkCosts

/-!
The actual edges of a pool seen on a completed cycle are exactly the
second joins for participating labels and no others. The stage ledger
excludes old edges, and the definition of the free graph excludes the
first joins.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

attribute [local instance 2500] Nibble.pointDec

namespace Route

variable (r : Route z R) {k : b.Ink i} {w : (r.after k).Walk v v}

lemma separate_real (j : b.BodyID) (k : b.Ink i) (x y : V) (he : (b.Q i j.val).Adj x y) :
    ¬ (c.F k).Adj x y := by
  intro hf
  have hh := s.ledger.stage s(x,y)
  rw [c.account] at hh
  have hd : (s.D j).Adj x y := (s.state j).pools i (by simp [pending]) he
  have ha := count_here s.D j s(x,y)
  have hc := count_here c.F k s(x,y)
  rw [count_eq.mpr (show s(x,y) ∈ (s.D j).edgeSet from hd)] at ha
  rw [count_eq.mpr (show s(x,y) ∈ (c.F k).edgeSet from hf)] at hc
  have := count_le b.G s(x,y)
  omega

lemma used_pool (j : b.BodyID) (k : b.Ink i) (x y : V) (he : (b.Q i j.val).Adj x y) :
    (r.after k).Adj x y ↔ (Ports.second r.replace j k).Adj x y := by
  refine ⟨?_,fun h ↦ Or.inr ⟨j,mem_univ _,Or.inr h⟩⟩
  rintro (hf|⟨l,_,hl⟩)
  · exact (separate_real j k x y he hf).elim
  have hj : (s.D j).Adj x y := (s.state j).pools i (by simp [pending]) he
  have hd : (s.D l).Adj x y := (c.frame.left_over z.paid l (r.joins.source l k hl)).1
  obtain rfl : j = l := Subtype.ext (c.frame.family.unique _ j.property _ l.property x y
    ((s.state j).sub hj) ((s.state l).sub hd))
  rcases hl with hf|hf
  · have hq : (c.T j).Q.Adj x y := by rw [c.frame.reserve]; exact he
    exact (separate_edges c j x y (r.stage.first_le r.post _ _ hf) hq).elim
  · exact hf

lemma label_iff {j : b.BodyID} :
    j ∈ r.labels k v ↔ ∃ p : Port r.P R k,
      (r.after k).Reachable v (siteOf r.P R k p) ∧ labelOf r.P R k p = j := by
  simp only [labels,participants,mem_image,mem_filter,mem_univ,true_and,onCircuit,
    decide_eq_true_eq]

lemma pool_exact (hw : w.IsCycle) (j : b.BodyID) :
    (b.Q i j.val).edgeFinset ∩ w.edges.toFinset =
      if j ∈ r.labels k v then r.pool j k else ∅ := by
  ext e
  rw [mem_inter,List.mem_toFinset]
  induction e using Sym2.inductionOn with
  | _ x y =>
    constructor
    · rintro ⟨hq,he⟩
      have hh := (r.used_pool j k x y (mem_edgeFinset.mp hq)).mp (w.edges_subset_edgeSet he)
      have hm : s(x,y) ∈ r.pool j k := mem_edgeFinset.mpr hh
      obtain ⟨p,hp,rfl,_⟩ := hh
      have hr : (r.after k).Reachable v (siteOf r.P R k p) :=
        ⟨w.takeUntil _ (w.fst_mem_support_of_mem_edges he)⟩
      have hj : j ∈ r.labels k v := r.label_iff.mpr ⟨p,hr,hp⟩
      rwa [if_pos hj]
    · split
      · rename_i hj
        intro he
        have hq := (Ports.source r.replace j k
          (show (Ports.second r.replace j k).Adj x y from mem_edgeFinset.mp he)).1
        rw [c.frame.reserve] at hq
        have hp : ∃ p : Port r.P R k, (r.after k).Reachable v (siteOf r.P R k p) := by
          obtain ⟨p,hp,_⟩ := r.label_iff.mp hj
          exact ⟨p,hp⟩
        exact ⟨mem_edgeFinset.mpr hq,r.pool_on hw hp hj _ he⟩
      · simp

end Route
end LinearArboricity.Payment
