import LinearArboricity.PaymentTaken

/-! No cycle can be created by the first joins alone. A path in the
auxiliary forest from an old end to a leaf leads to a port whenever
its projection lies in a cycle of the finished color. -/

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

variable (r : Route z R) {k : b.Ink i}
include r

variable {w : (r.after k).Walk v v}

lemma exposes (hw : w.IsCycle) (x : Ends.Tip c.F) (hk : x.1 = k)
    (hx : (r.after k).Reachable v x.2.1) :
    ∃ p : Port r.P R k, (r.after k).Reachable v (siteOf r.P R k p) := by
  obtain ⟨y,hy,hd⟩ := Dense.reaches_leaf r.stage.linear x
  have hh : y.1 = k ∧ (r.after k).Reachable v y.2.1 := by
    rw [reachable_iff_reflTransGen] at hy
    clear hd
    induction hy with
    | refl => exact ⟨hk,hx⟩
    | @tail a b _ hab ih =>
      have he := Dense.saturated (r.completed k).two hw ih.2
      have hf := r.follows ih.1 he hab
      exact ⟨hf.1, ih.2.trans hf.2⟩
  have he := Dense.saturated (r.completed k).two hw hh.2
  obtain ⟨j,hj⟩ := r.saturated_tip hh.1 he
  exact ⟨⟨j,y.2.1,y,mem_filter.mpr ⟨hj,r.leaf (by convert hd using 2)⟩⟩,hh.2⟩

lemma classify (hw : w.IsCycle) :
    (∃ h : (c.F k).Walk v v, h.IsCycle ∧ h.edgeSet = w.edgeSet) ∨
    (∃ p : Port r.P R k, (r.after k).Reachable v (siteOf r.P R k p)) := by
  by_cases hh : ∃ p : Port r.P R k, (r.after k).Reachable v (siteOf r.P R k p)
  · exact Or.inr hh
  left
  have hs : ∀ e ∈ w.edges, e ∈ (c.F k).edgeSet := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ha : (r.after k).Reachable v a := ⟨w.takeUntil a (w.fst_mem_support_of_mem_edges he)⟩
      have h' : (r.after k).Adj a b := w.edges_subset_edgeSet he
      rcases h' with ho | ⟨j,_,⟨_,x,hx,_⟩|⟨p,_,hp,_⟩⟩
      · exact ho
      · obtain ⟨hk,heq⟩ := r.assigned.place _ _ _ _ hx
        rw [← heq] at ha
        exact (hh (r.exposes hw x hk ha)).elim
      · exact (hh ⟨p,hp.symm ▸ ha⟩).elim
  exact ⟨w.transfer (c.F k) hs,hw.transfer hs,w.edgeSet_transfer hs⟩

end Route
end LinearArboricity.Payment
