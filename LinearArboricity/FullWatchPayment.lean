import LinearArboricity.FullWatchStored

/-! Payment tests also protect all windows in the current colors.
The initial family, archived sets, and all old windows are unchanged. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Setup

universe u

variable {V : Type u} [Fintype V] (b : Setup V) {A : Finset (Finset V)}
    {i : b.Time} {s : Position b i.val}

noncomputable def paymentWindows (c : ColorsAt b i s A) :=
  b.stored i s.F ∪ WindowSets.family c.F (window b.d)

noncomputable def paymentTests (w : b.Walls) (c : ColorsAt b i s A) :=
  Sum.elim (b.allTests w A) (Protect.exterior (b.paymentWindows c))

noncomputable def paymentBounds (w : b.Walls) (c : ColorsAt b i s A) :=
  Sum.elim (b.allBounds w A) (Protect.exteriorSize (b.paymentWindows c))

theorem payment_windows (c : ColorsAt b i s A) :
    Watch b.d 4 (b.paymentWindows c) :=
  (WindowSets.batches (b := b) (F := s.F) _ s.ledger.degree).collect c.all_windows
    (by exact_mod_cast b.transfer.two)

theorem guard_payment (w : b.Walls) (h : Watch b.d 5 A) (c : ColorsAt b i s A) :
    Protect.Measures (b.paymentTests w c) (b.paymentBounds w c) 6 b.d :=
  b.guard_extra w h (b.payment_windows c) (by decide)

end LinearArboricity.Payment.Setup
