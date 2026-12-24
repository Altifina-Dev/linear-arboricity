import LinearArboricity.FullWatchSides
import LinearArboricity.PaymentArchive

/-! All waiting groups can be tracked for the entire main run. At the
entry to stage i the panel includes the labels of every stage at least
i and the remainder. It can also retain earlier labels at no extra
asymptotic cost. The final summand holds sets saved during the run. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

universe u

variable {V : Type u} [Fintype V] {A : Finset (Finset V)}

namespace Setup
variable (b : Setup V)

noncomputable def fixedTests (w : b.Walls) :=
  Sum.elim (Protect.test b.A b.P)
    (Sum.elim b.permanentGraphs (Sum.elim b.waitingGraphs (b.bothSides w)))

noncomputable def fixedBounds (w : b.Walls) :=
  Sum.elim (Protect.ceiling b.A b.P b.d)
    (Sum.elim b.permanentBounds (Sum.elim b.waitingBounds (b.bothTotals w)))

theorem guard_fixed (w : b.Walls) :
    Protect.Measures (b.fixedTests w) (b.fixedBounds w) 5 b.d := by
  have hd : 2 ≤ b.d := by exact_mod_cast b.transfer.two
  have he := Protect.protect_all b.sampling b.exterior b.prepared.bundle.family
    b.prepared.bounded
  exact he.combine (b.permanent_graphs.combine
    (b.waiting_graphs.combine (b.waiting_sides w) hd) hd) hd

noncomputable def allTests (w : b.Walls) (A : Finset (Finset V)) :=
  Sum.elim (b.fixedTests w) (Protect.exterior A)

noncomputable def allBounds (w : b.Walls) (A : Finset (Finset V)) :=
  Sum.elim (b.fixedBounds w) (Protect.exteriorSize A)

theorem guard_all (w : b.Walls) (h : Watch b.d 5 A) :
    Protect.Measures (b.allTests w A) (b.allBounds w A) 6 b.d :=
  (b.guard_fixed w).combine h.measures (by exact_mod_cast b.transfer.two)

end Setup

theorem Archive.guard_all {b : Setup V} {i : b.Time} {s : Position b i.val}
    {P : Result b} {A₀ : Finset (Finset V)} (h : Archive P A₀ s A) (w : b.Walls) :
    Protect.Measures (b.allTests w A) (b.allBounds w A) 6 b.d :=
  b.guard_all w (h.watch i.isLt.le)

end LinearArboricity.Payment
