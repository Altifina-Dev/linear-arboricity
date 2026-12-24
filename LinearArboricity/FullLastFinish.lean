import LinearArboricity.FullLastCarry
import LinearArboricity.FullMarkedMain
import LinearArboricity.PaymentEnd

/-! The two real transfers at cost two only create new vacancies.
Retagging partitions the tags at the same vertex. -/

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

lemma degree_children {H L : SimpleGraph V} {C : Bool → SimpleGraph V} {l : ℕ}
    (h : Free.Children H l C) (hs : H ≤ L) (x : V) :
    (C false).degree x + (C true).degree x ≤ L.degree x := by
  have hd : Disjoint ((C false).neighborFinset x) ((C true).neighborFinset x) := by
    refine disjoint_left.mpr fun y h₁ h₂ => ?_
    have he : (C false ⊓ C true).Adj x y :=
      ⟨(mem_neighborFinset _ _ _).mp h₁,(mem_neighborFinset _ _ _).mp h₂⟩
    rw [h.disjoint.eq_bot] at he
    exact he
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree,← card_union_of_disjoint hd]
  refine card_le_card fun y hy => (mem_neighborFinset _ _ _).mpr (hs ?_)
  rw [← h.cover]
  exact (mem_union.mp hy).imp (mem_neighborFinset _ _ _).mp (mem_neighborFinset _ _ _).mp

def vacancies (σ : Spec V) (S : Bag V) (p : Supply b i s A D n W I U) :=
  SocketRoom σ S p.L (fun w v => ∑ j, (p.tags j w v).card) 2

lemma distribute {C : W → Bool → SimpleGraph V} {B : Finset ↥p.S}
    {B' : Finset ↥(survives p.S (blocked p.M B))}
    (h : vacancies σ S p)
    (hc : ∀ w, Free.Children ((p.L w \ moved B) \ moved B') (Free.target b.d) (C w))
    (hf : ∀ c v, (colorGraph C order c).degree v + ∑ j, (p.task order z j).tag c v ≤ 2) :
    ∃ R : b.Ink i → Bag V, Distribution S R ∧ (∀ j, Separate σ (R j)) ∧
      ∀ c v, (colorGraph C order c).degree v + (∑ j, (p.task order z j).tag c v) +
        (row σ (R c) v).card ≤ 2 := by
  let L : W × Bool → SimpleGraph V := fun j => C j.1 j.2
  let M := fun (c : W × Bool) (v : V) => ∑ j, (p.task order z j).tag (order c) v
  have hh (c v) : (L c).degree v + M c v ≤ 2*1 := by
    have := hf (order c) v
    change (C (order.symm (order c)).1 (order.symm (order c)).2).degree v + M c v ≤ 2 at this
    rw [Equiv.symm_apply_apply] at this
    exact this
  have he (w v) : M (w,false) v + M (w,true) v ≤ ∑ j, (p.tags j w v).card := by
    unfold M
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [p.count,p.count]
    exact (Balance.piece_count (p.tags j w v) z).le
  obtain ⟨R,hR,hr,hspace⟩ := SocketRoom.split (k := 1) h hh
    (fun w => degree_children (hc w) (sdiff_le.trans sdiff_le)) he
  refine ⟨_,hR.reindex order.symm,fun j => hr _,?_⟩
  intro j v
  simpa only [M,Equiv.apply_symm_apply] using hspace (order.symm j) v

include p in
theorem finish_marked [Nonempty V] (ht : b.θ ≤ 1) (hd : Transfer.Large power b.d)
    (hfit : vacancies σ S p) :
    ∃ c : ColorsAt b i s A, ExitReady c ∧ Placed σ S c := by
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
  exact ⟨c,ColorsAt.exit_starts (c := c) ht starts,p.distribute hfit (B := B) (B' := B') tests.children capacity⟩

end Supply

end LinearArboricity.Payment.Endgame
