import LinearArboricity.PaymentReport
import LinearArboricity.CutTransferWalkExact

/-! Count physical pool edges by intersection with a joined cycle.
In the small-family case the count is of disjoint selected windows
on that same cycle. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c} {v : V}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

attribute [local instance 2500] Nibble.pointDec

private lemma marked_endpoints {V : Type u} [Fintype V] {A : Finset (Sym2 V)}
    {f : V → Bool} {e : Sym2 V} (he : e ∈ markedPairs A f) :
    ∀ x ∈ e, f x = true := (mem_filter.mp he).2

namespace Route

variable (r : Route z R) {k : b.Ink i} {w : (r.after k).Walk v v}

lemma pool_intersection (hw : w.IsCycle) :
    (univ.biUnion (fun j : b.BodyID => (b.Q i j.val).edgeFinset)) ∩ w.edges.toFinset =
      (r.labels k v).biUnion fun j => r.pool j k := by
  ext e
  constructor
  · intro he
    obtain ⟨he,hc⟩ := mem_inter.mp he
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
    have hh := mem_inter.mpr ⟨hj,hc⟩
    rw [r.pool_exact hw] at hh
    split at hh
    · exact mem_biUnion.mpr ⟨_,by assumption,hh⟩
    · exact (notMem_empty _ hh).elim
  · intro he
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp he
    have hh : e ∈ (b.Q i j.val).edgeFinset ∩ w.edges.toFinset := by
      rwa [r.pool_exact hw,if_pos hj]
    obtain ⟨hu,hv⟩ := mem_inter.mp hh
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,hu⟩,hv⟩

/-- A label belongs to the family precisely when every one of its
ports is on the physical cycle, as witnessed by any given port. -/
theorem port_iff (hw : w.IsCycle) (p : Port r.P R k) :
    labelOf r.P R k p ∈ r.labels k v ↔ siteOf r.P R k p ∈ w.support := by
  constructor
  · intro hp
    obtain ⟨q,hq,_⟩ := r.label_iff.mp hp
    have hh := ((r.joined hw ⟨q,hq⟩).member r.replace p).mp hp
    exact w.fst_mem_support_of_mem_edges ((r.completed k).on_walk hw p (of_decide_eq_true hh))
  · intro hp
    exact r.label_iff.mpr ⟨p,⟨w.takeUntil _ hp⟩,rfl⟩

theorem selected_ends (hw : w.IsCycle) {e : Sym2 (Ends.Tip c.F)}
    (he : eligibleWindow (Ends.mates c.F) R (Ends.Long c.F b.d) k e)
    (hf : ∀ x ∈ e, r.f x = true)
    (hs : ∀ a ∈ Ends.piece c.F b.d e, a ∈ w.edges) :
    ∀ x ∈ e, ∃ p : Port r.P R k,
      tokenOf r.P R k p = x ∧ siteOf r.P R k p ∈ w.support := by
  have hpos : 0 < (Ends.piece c.F b.d e).card := by
    rw [(Ends.chosen he.2.1).length]
    exact Nat.ceil_pos.mpr (pow_pos b.large.regular.pos _)
  obtain ⟨a,ha⟩ := card_pos.mp hpos
  obtain ⟨u,t,rfl⟩ : ∃ u v, a = s(u,v) := Sym2.inductionOn a fun u v => ⟨u,v,rfl⟩
  intro x hx
  obtain ⟨j,_,z,hz⟩ := he.2.2 x hx
  obtain ⟨p,rfl,_⟩ := r.stage.mark_port hz (hf x hx)
  have hr := (r.assigned.path k e he _ hx u t ha).1
  rw [(r.projection p).2] at hr
  have hu : (r.after k).Reachable v u :=
    ⟨w.takeUntil _ (w.fst_mem_support_of_mem_edges (hs _ ha))⟩
  exact ⟨p,rfl,(r.port_iff hw p).mp (r.label_iff.mpr
    ⟨p,hu.trans (hr.symm.mono (r.old_le k)),rfl⟩)⟩

/-- Lemma 11.9. The label set is the family of expanders of this cycle.
Both parts count edges of the original graph without multiplicity. -/
theorem joined_counts (g : Scale.Growth 60000000 b.d) (h : Picked r)
    (hw : w.IsCycle)
    (hp : ∃ x : Port r.P R k, (r.after k).Reachable v (siteOf r.P R k x)) :
    let U := r.labels k v
    let Q := fun j : b.BodyID => (b.Q i j.val).edgeFinset
    let C := w.edges.toFinset
    let H := Ends.piece c.F b.d
    let mass := ∑ j ∈ U, Body.weight b.d j.val
    (∀ j ∈ U, |((Q j ∩ C).card:ℝ) - tau b.d*Body.weight b.d j.val| ≤
      tau b.d*Body.weight b.d j.val/L3 b.d^20) ∧
    (|(((univ.biUnion Q) ∩ C).card:ℝ) - tau b.d * mass| ≤ tau b.d * mass / L3 b.d^20) ∧
    (mass ≤ (1+b.θ/2)*b.d →
      ∃ B : Finset (Sym2 (Ends.Tip c.F)),
        tau b.d^2*b.d/L2 b.d^230/2 ≤ (B.card:ℝ) ∧
        tau b.d^2*b.d*L2 b.d^260 ≤ ((B.biUnion H).card:ℝ) ∧
        B.biUnion H ⊆ C ∧
        (∀ e ∈ B, eligibleWindow (Ends.mates c.F) R (Ends.Long c.F b.d) k e ∧
          (∀ x ∈ e, r.f x = true) ∧ Ends.Window c.F b.d e (H e) ∧
          ∀ x ∈ e, ∃ p : Port r.P R k, tokenOf r.P R k p = x ∧
            siteOf r.P R k p ∈ w.support) ∧
        (B : Set (Sym2 (Ends.Tip c.F))).PairwiseDisjoint (fun e => pathEnds (H e))) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [r.pool_exact hw,if_pos hj]
    exact r.pool_count h.sums g j k
  · rw [r.pool_intersection hw]
    exact r.pool_total h.sums g _ k
  · intro hu
    obtain ⟨B,h₁,h₂,he,hg,ht⟩ := r.selected_windows hw hp r.assigned.fixed r.assigned.path
      (h.exits k _ (r.labels_present hw hp) hu)
    refine ⟨B,h₁,h₂,biUnion_subset.mpr fun e ha a hb =>
      List.mem_toFinset.mpr (he e ha a hb),?_,?_⟩
    · intro e ha
      have hw' := Ends.chosen (hg e ha).2.1
      have hpos : 0 < (Ends.piece c.F b.d e).card := by
        rw [hw'.length]
        exact Nat.ceil_pos.mpr (pow_pos b.large.regular.pos _)
      obtain ⟨a,ha'⟩ := card_pos.mp hpos
      obtain ⟨u,v,rfl⟩ : ∃ u v, a = s(u,v) := Sym2.inductionOn a fun u v => ⟨u,v,rfl⟩
      have hm := marked_endpoints (ht e ha u (mem_biUnion.mpr ⟨s(u,v),ha',by simp⟩))
      exact ⟨hg e ha,hm,hw',r.selected_ends hw (hg e ha) hm (he e ha)⟩
    · intro e he a ha hn
      exact disjoint_left.mpr fun x hx hy =>
        hn (r.assigned.fixed.unique k e a (hg e he) (hg a ha) x hx hy)

end Route
end LinearArboricity.Payment
