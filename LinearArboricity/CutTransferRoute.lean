import LinearArboricity.PaymentClassify
import LinearArboricity.CutTransferWindowEdges

/-!
The exit estimates survive the actual contraction of all paths after
the first joins. A reachable unmatched end has a token by saturation.
The outside pairing therefore follows the old path up to that end.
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

variable {D : Finset b.BodyID → Prop} {L : Sym2 (Ends.Tip c.F) → Prop}
    {H : Sym2 (Ends.Tip c.F) → Finset (Sym2 V)}

theorem Moves.route_exits (z : Moves c W) (hr : z.Assigned R) (g : Scale.Growth 60000000 b.d)
    (hh : Frame.Adequate.{u} b.d) (ex : ExitSupply (Ends.mates c.F) R L D b.d)
    (wi : FixedWindows (Ends.mates c.F) R L H b.d) :
    ∃ r : Route z R,
      Sums c.T R z.X b.d (b.time i) r.f ∧
      (∀ k (S : Finset b.BodyID), S.Nonempty → D S → tau b.d^2*b.d/L2 b.d^230/2 ≤
        ((markedPairs (exits (Ends.mates c.F) R L k S) r.f).card:ℝ)) ∧
      ∀ w, ((markedPairs (windowsAt (Ends.mates c.F) R L H w) r.f).card:ℝ) ≤
        4*tau b.d^2*(b.ks.get i) := by
  obtain ⟨n,l,a,e,f,P,hs,hf,he,hw⟩ :=
    c.frame.match_exits z.paid.toChosen hr.sites hr.card g b.growth hh ex wi
  obtain ⟨p,q,d,_,hp⟩ := z.rerouted hr.sites hr.card hs g
  exact ⟨⟨hr,n,l,a,e,f,P,hs,p,q,hp,d⟩,hf,he,hw⟩

namespace Route

variable (r : Route z R) {k : b.Ink i}
include r

noncomputable def onCircuit (r : Route z R) (k : b.Ink i) (v : V) (x : Port r.P R k) :=
  decide ((r.after k).Reachable v (siteOf r.P R k x))

lemma projection (x : Port r.P R k) :
    (tokenOf r.P R k x).1 = k ∧ (tokenOf r.P R k x).2.1 = siteOf r.P R k x :=
  r.assigned.place _ _ _ _ (mem_filter.mp x.2.2.property).1

variable {w : (r.after k).Walk v v}

lemma joined (hw : w.IsCycle)
    (h : ∃ x : Port r.P R k, (r.after k).Reachable v (siteOf r.P R k x)) :
    StageRanks.Joined (Ends.mates c.F) r.P R k (r.p k) (r.q k) (r.onCircuit k v) := by
  obtain ⟨x,hx⟩ := h
  have hc := r.completed k
  refine ⟨⟨x,decide_eq_true hx⟩,?_,?_,?_⟩
  · have hh (a) (ha : (r.after k).Reachable v (siteOf r.P R k a)) :
        (r.after k).Reachable v (siteOf r.P R k (r.p k a)) :=
      ha.trans ((hc.paired hw a ha).mono hc.sub)
    intro a
    exact decide_eq_decide.mpr ⟨hh a,fun he ↦ by
      simpa only [hc.pair.inverse a] using hh _ he⟩
  · intro a
    exact decide_eq_decide.mpr ⟨fun he ↦ he.trans (hc.edge a).reachable,
      fun he ↦ he.trans (hc.edge a).reachable.symm⟩
  · intro a ha y hy hu
    have hr : (r.after k).Reachable v (siteOf r.P R k a) := of_decide_eq_true ha
    have hk := r.projection a
    have hy' : (c.F k).Reachable (siteOf r.P R k a) y.2.1 := by
      simpa only [hk.1,hk.2] using hy.2.2
    have hf := Dense.saturated hc.two hw (hr.trans (hy'.mono (r.old_le k)))
    obtain ⟨j,hj⟩ := r.saturated_tip (hy.2.1.symm.trans hk.1) hf
    let a' : Port r.P R k := ⟨j,y.2.1,y,mem_filter.mpr ⟨hj,hu⟩⟩
    have hn : a ≠ a' := fun he ↦ hy.1 (congrArg (tokenOf r.P R k) he)
    have ht : c.F k ≤ r.before k := fun _ _ he ↦ Or.inl he
    rw [hc.pair.follow a a' ⟨hn,hy'.mono ht⟩]
    rfl

end Route
end LinearArboricity.Payment
