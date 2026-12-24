import LinearArboricity.FullOrderedPayments
import LinearArboricity.FullStoredOutput

/-! Record the ordered blocks themselves for the same payment
that balances the tokens in each actual stage. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

open Body Scale Waiting Splitting Cycles Cycles.StageRanks Terminal.Sequence Sockets

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {σ : Spec V}
    {S T : Bag V} {W : b.Time → Bag V} {u₀ : Dir V}

def OrderedPayment (b : Setup V) : Rule b :=
  fun c z => Protect.OrderedIntervals (b.paymentTests b.walls c) b.d 8 z.U ∧
    Protect.OrderedIntervals (payMeasures c c.saved) b.d 8 z.U

theorem ordered_choice (b : Setup V) : CanPay (OrderedPayment b) := by
  intro i s A c ha
  obtain ⟨z,_,ht,hc⟩ :=
    ordered_payments c ha c.watch (b.guard_payment b.walls ha c)
  exact ⟨z,ht,hc⟩

theorem ordered_batches (main : Detailed b σ W) (ht : b.θ ≤ 1) (hi : iota b.w ≤ b.θ/1000)
    (g : Scale.Growth 60000000 b.d) (hh : Frame.FilterReady.{u} b.d) :
    ∃ f : Run b (ListReport b) (Prime.guards b),
      ∀ i, BatchRecord (OrderedPayment b) σ (W i) i (f.last.F i) f.A :=
  run_stored main (ordered_choice b) ht hi g hh

theorem OrderedPayment.toProtected {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {c : ColorsAt b i s A} {z : Moves c c.saved}
    (h : OrderedPayment b c z) : ProtectedPayment b c z :=
  ⟨h.1.toIntervals,h.2.toIntervals⟩

end LinearArboricity.Payment
