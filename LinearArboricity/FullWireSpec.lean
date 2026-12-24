import LinearArboricity.TurnRoom
import LinearArboricity.FullSocketBounds

/-! A class of two sockets uses a spare midpoint, named by one of
the deleted edges. Each socket takes one vacancy at its site. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Channel Channel.Turn

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

abbrev Wiring (I V : Type u) (k : ℕ) := I → V → Fin (2*k) → Option (Sym2 V)

noncomputable def tied (g : Wiring I V k) (l : Labels U J I V)
    (H : I → SimpleGraph V) (i : I) (e : Sym2 V) : Finset (Dart I V U J k) :=
  (univ.filter (fun p : V × Fin (2*k) =>
    p.2.val < gaps l H k i p.1 ∧ g i p.1 p.2 = some e)).image
      (fun p => vacancy k i p.1 p.2)

structure Bonds (g : Wiring I V k) (l : Labels U J I V) (H : I → SimpleGraph V) : Prop where
  few : ∀ i x (t : Fin (2*k)), t.val < gaps l H k i x → 2 ≤ t.val → g i x t = none
  clear : ∀ i j x (t : Fin (2*k)) e, t.val < gaps l H k i x → g i x t = some e → e ∉ (H j).edgeSet
  pair : ∀ i e, ∃ n, (tied g l H i e).card = 2*n

end LinearArboricity.Sockets
