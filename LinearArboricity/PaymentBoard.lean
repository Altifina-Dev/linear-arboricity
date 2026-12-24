import LinearArboricity.PaymentBoardData
import LinearArboricity.PaymentBoardHigh

/-! Opening the first board with one group, all coarse real
edges and the two tags per virtual edge. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential Body

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

theorem initial_board (c : Course b i s A D n) :
    ∃ (I U : Type u) (_ : Fintype I) (_ : Fintype U)
      (p : Board b i s A D n (b.ks.get i) 0 0 I U), High p := by
  obtain ⟨o,ho,hq,he⟩ := First.fresh b i
  let p : Board b i s A D n (b.ks.get i) 0 0 First.UnitGroup (First.Tag b i) :=
    ⟨s.L,s.M,s.X,fun _ => edgeList (b.real i),fun _ => o,First.labels D o,
      First.exposure s A,First.data c ho hq,fun _ => ho.sub (First.real_in b i),
      fun _ => First.real_sub b i,First.left D o,First.right o c.matches_task⟩
  exact ⟨_,_,_,_,p,fun _ => First.stable s he ho hq⟩

end LinearArboricity.Channel
