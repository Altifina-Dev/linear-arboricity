import LinearArboricity.FullMarkedMain
import LinearArboricity.FullMarkedOutput
import LinearArboricity.PaymentOutput
import LinearArboricity.FullSocketSeries

/-! Each batch keeps the distribution of its socket names as the joins
replace the tags by actual edges. The report at every later stage carries
both this distribution and the cycle-list conclusion. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

open Body Scale Waiting Splitting Cycles Cycles.StageRanks Terminal.Sequence Sockets

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {σ : Spec V}
    {S T : Bag V} {W : b.Time → Bag V} {u₀ : Dir V}

variable {i : b.Time} {s : Position b i.val} {A B : Finset (Finset V)}
    {c : ColorsAt b i s A} {z : Moves c B} {J : b.BodyID → b.Batch i}

lemma Placed.painted (hc : Placed σ S c) (hj : Joins z J) :
    ∃ R, Painted σ S (filled c.F J) R := by
  obtain ⟨R,hr,hs,hh⟩ := hc
  refine ⟨R,hr,hs,fun j v ↦ ?_⟩
  have he : (filled c.F J j).degree v ≤
      (c.F j).degree v + (joined (fun l ↦ J l j) univ).degree v := by
    convert degree_sup (c.F j) (joined (fun l ↦ J l j) univ) v using 1
    unfold filled
    congr 1
    exact Subsingleton.elim _ _
  refine (Nat.add_le_add_right (he.trans (Nat.add_le_add_left
    ((degree_sum (fun l ↦ J l j) v).trans ?_) _)) _).trans (hh j v)
  exact sum_le_sum fun l _ ↦ (hj.counts l j v).le.trans (z.paid.available l j v).1

def MarkedReport (b : Setup V) (σ : Spec V) (W : b.Time → Bag V) : Result b :=
  fun i F Y ↦ ListReport b i F Y ∧ ∃ R, Painted σ (W i) F R

lemma marked_reassemble
    (h : Reassembles b (fun _ _ _ c ↦ ExitReady c) (ListReport b)) :
    Reassembles b (fun i _ _ c ↦ ExitReady c ∧ Placed σ (W i) c) (MarkedReport b σ W) := by
  intro i s A c hc
  obtain ⟨U,hu,k⟩ := h i s A c hc.1
  refine ⟨U,hu,fun z ↦ ?_⟩
  obtain ⟨J,B,hj,hl,hr⟩ := k z
  exact ⟨J,B,hj,hl,hr.size,fun Y hy hd ↦ ⟨hr.stable Y hy hd,hc.2.painted hj⟩⟩

lemma marked_run (main : MarkedMain b σ W)
    (h : Reassembles b (fun _ _ _ c ↦ ExitReady c) (ListReport b)) :
    ∃ f : Run b (ListReport b) (Prime.guards b),
      ∀ i, ∃ R, Painted σ (W i) (f.last.F i) R := by
  obtain ⟨f⟩ := run main (marked_reassemble h) (Prime.guard_size b)
  have ha : Archive (ListReport b) (Prime.guards b) f.last f.A :=
    ⟨f.guard.size,f.guard.overlap,f.guard.base,f.guard.fixed,
      fun i hi Y hy hl ↦ (f.guard.reports i hi Y hy hl).1⟩
  refine ⟨⟨f.last,f.A,ha,f.slack⟩,fun i ↦ ?_⟩
  have hh : Loss f.last.X f.last.X f.A (iota b.w / 2) := by
    intro Y _
    simp only [sdiff_self,bot_eq_empty,inter_empty,card_empty,Nat.cast_zero]
    have := b.scales.iota_pos
    positivity
  exact (f.reports (Subset.refl _) hh i).2

end LinearArboricity.Payment
