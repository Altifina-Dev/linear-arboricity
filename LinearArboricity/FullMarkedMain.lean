import LinearArboricity.PaymentAssemble
import LinearArboricity.FullCoarseReady

/-! The precise extra information needed from each main stage.
The receiver need never use a replacement edge. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Payment
open Sockets

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)}

def Placed (σ : Spec V) (S : Bag V) (c : ColorsAt b i s A) :=
  ∃ R : b.Ink i → Bag V, Distribution S R ∧ (∀ j, Separate σ (R j)) ∧
    ∀ j v, (c.F j).degree v + (∑ a, (c.T a).tag j v) + (row σ (R j) v).card ≤ 2

def MarkedMain (b : Setup V) (σ : Spec V) (W : b.Time → Bag V) :=
  Divides b (fun i _ _ c => ExitReady c ∧ Placed σ (W i) c)

end LinearArboricity.Payment
