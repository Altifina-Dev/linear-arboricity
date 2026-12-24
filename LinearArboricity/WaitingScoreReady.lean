import LinearArboricity.WaitingScoreDivide

/-! The terminal conclusion implies the cancellation-resistant
exit assertion in the payment interface. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Payment
open Terminal.Outlet Terminal.Project

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {c : ColorsAt b i s A}

theorem ColorsAt.exit_starts (ht : b.θ ≤ 1)
    (h : Starts c.F c.amountOf
      (fun B => B.Nonempty ∧ (∑ j ∈ B, Body.weight b.d (c.T j).J) ≤ (1+b.θ/2)*b.d) b.d) :
    ExitReady c := by
  intro R hr hp hs k U hu ha hc
  have m : Marking c.F R c.amountOf := ⟨hr,hp,hs⟩
  have hh : ∑ j ∈ U, Body.weight b.d (c.T j).J ≤ (1+b.θ/2)*b.d := by
    simp only [c.source.body]
    exact ha
  exact m.many b.large (h k U ⟨hu,hh⟩) (ha.size ht) hc

end LinearArboricity.Payment
