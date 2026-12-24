import LinearArboricity.PaymentEndMeasure
import LinearArboricity.PaymentEndDecision
import LinearArboricity.PaymentAssemble

/-! The terminal theorem, including the case of no expander bodies,
delivers the unprimed split used by the stage induction. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Endgame

open Scale Body Waiting Splitting Fragments Terminal Terminal.Project
  Terminal.Links Terminal.Trace Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m : ℕ}
    {W I U : Type u} [Fintype W] [Fintype I] [Fintype U]

namespace Supply

variable (p : Supply b i s A D n W I U) {z : I → Bool} {Y : Finset V}
    {order : W × Bool ≃ b.Ink i}

open Transfer

include p in
theorem finish [Nonempty V] (ht : b.θ ≤ 1) (hd : Transfer.Large power b.d) :
    ∃ c : ColorsAt b i s A, ExitReady c := by
  letI : Nonempty W := p.inhabited
  obtain ⟨B,B',Z,Q,C,z,h₁,h₂,starts,tests,capacity,fees,windows,loss⟩ :=
    finish_all hd le_rfl p.exposed.receiver p.eligible p.measures p.sub p.girth
      p.sparse p.unique p.windows p.fits p.room p.distinct p.position p.samples
      p.reserved p.order (positive b i) (scale b) p.subjects p.X
  have hc := p.capacity p.order z (colorGraph C p.order) capacity
  obtain ⟨hpay,hcost⟩ := p.payments h₁.fresh h₂.fresh loss
  obtain ⟨N,_,name,bit,x,law,level,he⟩ := tests.exists_law
  have hx : p.X ⊆ p.X ∪ blocked p.M B ∪ blocked (remain p.M B) B' :=
    subset_union_left.trans subset_union_left
  obtain ⟨book,waste⟩ := p.last p.order hc law level he hx hcost
  have hm := p.exposed.extends_receiver.trans ((transfer_mono (E := B) p.eligible p.H).trans
    (transfer_mono (E := B') h₁.survives _))
  let c : ColorsAt b i s A :=
    ⟨_,_,_,p.m+2,colorGraph C p.order,p.task p.order z,
      ⟨h₂.receiver,hm,p.exposed.grows.trans hx,p.rounds,hpay,
        p.account p.order h₁.survives tests.children,capacity,p.totals p.order z,
        p.tested p.order book hc waste (fees _ _ p.history),p.cuts book p.order,
        fun c => (tests.children (p.order.symm c).1).girth (p.order.symm c).2,
        p.final_windows windows p.order⟩,p.same p.order z⟩
  exact ⟨c,ColorsAt.exit_starts (c := c) ht starts⟩

end Supply

theorem main [Nonempty V] (ht : b.θ ≤ 1) (hd : Transfer.Large power b.d) (h : Prepared b) :
    MainSplit b := by
  intro i s A watch
  obtain ⟨D,n,W,I,U,_,_,_,⟨p⟩⟩ := h i s A watch
  exact p.finish ht hd

end LinearArboricity.Payment.Endgame
