import LinearArboricity.FullScopePass
import LinearArboricity.FullScopeFinish

/-! The two transfers in the last split use the stated budget even
when the earlier costs of the stage are omitted. -/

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

open Channel Sockets
variable {σ : Spec V} {S : Bag V}


variable {R : W → Bag V}

include p in
theorem descend [Nonempty V] (ht : b.θ ≤ 1) (hd : Transfer.Large power b.d)
    (hfit : Located σ S R p.L (fun w v => ∑ j, (p.tags j w v).card) 2) :
    ∃ (c : ColorsAt b i s A) (F : b.Ink i → Bag V), ExitReady c ∧
      Located σ S F c.F (fun t v => ∑ j, (c.T j).tag t v) 1 ∧
      Descent p.L p.tags p.X R c F (fun t => (p.order.symm t).1) 2 ∧
      Comparison D (fun j w => |(Terminal.Project.diff (bundle p.tags j w) p.f:ℝ)|)
        c.T (fun t => (p.order.symm t).1) b.d 8 := by
  letI : Nonempty W := p.inhabited
  obtain ⟨B,B',Z,Q,C,z,h₁,h₂,starts,tests,capacity,fees,compare,windows,loss⟩ :=
    finish_compare hd le_rfl p.exposed.receiver p.eligible p.measures p.sub p.girth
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
  obtain ⟨F,hF,hs⟩ := p.pass hfit (B := B) (B' := B') tests.children capacity
  refine ⟨c,F,ColorsAt.exit_starts (c := c) ht starts,hF,⟨?_,?_,?_,hs,?_⟩,compare _ _ p.history⟩
  · intro j
    exact ((tests.children (p.order.symm j).1).sub (p.order.symm j).2).trans
      (sdiff_le.trans sdiff_le)
  · intro f
    rw [← Equiv.sum_comp p.order,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,Equiv.symm_apply_apply,mul_two]
  · intro j v f
    change (∑ t, f (p.order.symm t).1 * (p.task p.order z j).tag t v) = _
    rw [← Equiv.sum_comp p.order,Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ => ?_
    simp only [Fintype.sum_bool,Equiv.symm_apply_apply,p.count,← mul_add]
    exact congrArg (f w * ·) ((add_comm _ _).trans (Balance.piece_count (p.tags j w v) z))
  · intro a
    have hu : Disjoint p.X (blocked p.M B ∪ blocked (remain p.M B) B') :=
      disjoint_union_right.mpr ⟨h₁.fresh,h₂.fresh.mono_left subset_union_left⟩
    have eq : c.X \ p.X = blocked p.M B ∪ blocked (remain p.M B) B' := by
      change (p.X ∪ blocked p.M B ∪ blocked (remain p.M B) B') \ p.X = _
      rw [union_assoc]
      ext v
      have hh : v ∈ p.X → v ∉ blocked p.M B ∪ blocked (remain p.M B) B' :=
        fun hx => disjoint_left.mp hu hx
      simp only [mem_sdiff,mem_union] at hh ⊢
      tauto
    rw [eq]
    exact loss (.inl a)

end Supply

end LinearArboricity.Payment.Endgame
