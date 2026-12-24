import LinearArboricity.PaymentDivision

/-! The payment part of a stage, including the protection of sets
chosen after the split. The fixed tests persist for the entire run. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {J : SimpleGraph V} {v u : V}
    {c : ColorsAt b i s A}
open Job

structure Moves (c : ColorsAt b i s A) (W : Finset (Finset V)) where
  U : Finset (Finset V)
  p : ∀ j, Plan (c.T j)
  x : Job p → V × V
  paid : Paid c.T b.d 8 (b.quota i) (b.time i) (fee b.d b.w i.val) (10*b.C)
    (iota b.w) b.G c.L c.M c.X (Sum.elim (b.measure A) (Protect.exterior W))
    (Sum.elim (b.amount A) (Protect.exteriorSize W)) U p x

theorem ColorsAt.pay (c : ColorsAt b i s A) (ha : Watch b.d 5 A)
    (hw : Watch b.d 5 W) : Nonempty (Moves c W) := by
  have hm := (b.measures ha).combine hw.measures (by exact_mod_cast b.transfer.two)
  obtain ⟨U,p,x,hx⟩ := c.frame.pay b.scales b.low b.high (fun _ _ h => h.1)
    c.split.receiver c.fresh hm b.transfer
  exact ⟨⟨U,p,x,hx⟩⟩

namespace Moves

variable (z : Moves c W)

noncomputable def L := enlarged c.L c.M z.x
noncomputable def M := spare c.M z.x
noncomputable def X := c.X ∪ blocked c.M z.x

lemma basic : History b.d b.w (10*b.C) (tests b.A b.P b.H b.S b.R b.E)
    (sizes b.A b.P b.H b.S b.R b.E b.d b.n) b.X₁ z.X (i.val+1) (s.t+c.t) :=
  c.basic.payment b.protect fun a => z.paid.protection (Sum.inl (Sum.inl a))

lemma grows : s.L ⊔ s.M ≤ z.L ⊔ z.M := c.split.extends_receiver.trans z.paid.mono

lemma extra {Y : Finset V} (hy : Y ∈ W) :
    ((Y ∩ (z.X \ c.X)).card : ℝ) ≤
      8192 * (10*b.C * fee b.d b.w i.val) * Y.card := by
  have he : Y ∩ (z.X \ c.X) ⊆ Y ∩ blocked c.M z.x := by
    intro v hv
    obtain ⟨hv,hy⟩ := mem_inter.mp hv
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hy
    exact mem_inter.mpr ⟨hv,(mem_union.mp hh).resolve_left hn⟩
  refine (Nat.cast_le.mpr (card_le_card he)).trans ?_
  rw [← Protect.indicator_sum]
  exact z.paid.protection (Sum.inr ⟨Y,hy⟩)

lemma increment {Y : Finset V} (hy : Y ∈ A) :
    ((Y ∩ (z.X \ s.X)).card : ℝ) ≤
      (used b.d b.w (10*b.C) (i.val+1) (s.t+c.t) -
        used b.d b.w (10*b.C) i.val s.t) * Y.card := by
  have he : Y ∩ (z.X \ s.X) ⊆ Y ∩ (c.X \ s.X) ∪ Y ∩ blocked c.M z.x := by
    intro v hv
    obtain ⟨hv,hy⟩ := mem_inter.mp hv
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hy
    rcases mem_union.mp hh with hh | hh
    · exact mem_union_left _ (mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨hh,hn⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hv,hh⟩)
  have ht : ∑ v ∈ c.X \ s.X, Protect.indicator Y v ≤ c.t * (2 / log b.d ^ 3) * Y.card :=
    c.split.measure (Sum.inr ⟨Y,hy⟩)
  have hp : ∑ v ∈ blocked c.M z.x, Protect.indicator Y v ≤
      8192 * (10*b.C * fee b.d b.w i.val) * Y.card :=
    z.paid.protection (Sum.inl (Sum.inr ⟨Y,hy⟩))
  rw [Protect.indicator_sum] at ht hp
  refine (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add ht hp).trans_eq ?_
  unfold used
  rw [sum_range_succ, Nat.cast_add]
  ring

end Moves

structure Joins (z : Moves c W) (J : b.BodyID → b.Batch i) : Prop where
  apart : ∀ l, Apart (J l) univ
  source : ∀ l a, J l a ≤ (c.T l).R ⊔ unused z.p z.x l
  counts : ∀ l a v, (J l a).degree v = tokens z.p z.x l a v

namespace Joins
variable {z : Moves c W} {J : b.BodyID → b.Batch i} (h : Joins z J)
include h

lemma capacity (a : b.Ink i) (v : V) :
    (c.F a).degree v + ∑ l, (J l a).degree v ≤ 2 := by
  refine le_trans (Nat.add_le_add_left ?_ _) (c.split.capacity a v)
  exact sum_le_sum fun l _ => (h.counts l a v).le.trans (z.paid.available l a v).1

lemma ledger :
    Ledger b.G (z.L ⊔ z.M) b.remainder b.real (rest s.D (paid z.p z.x) J)
      (Function.update s.F i (filled c.F J)) (i.val+1) :=
  s.ledger.commit c.account (z.paid.formula c.L) (c.frame.holds z.paid)
    (fun l a => (h.source l a).trans (c.frame.left_over z.paid l)) h.apart h.capacity

noncomputable def next (h : Joins z J) : Position b (i.val+1) where
  L := z.L
  M := z.M
  X := z.X
  D := rest s.D (paid z.p z.x) J
  F := Function.update s.F i (filled c.F J)
  t := s.t+c.t
  time := c.time
  receiver := z.paid.receiver
  grows := s.grows.trans z.grows
  history := z.basic
  ledger := h.ledger
  state := fun l => c.frame.advance z.paid l (J l) (h.apart l) (h.source l) (h.counts l)

end Joins
end LinearArboricity.Payment
