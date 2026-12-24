import LinearArboricity.Paint
import Mathlib.Tactic.Linarith

/-! A cut causes an error of at most two at the visited vertex. Between
two successive marks the intermediate contributions cancel exactly. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v} {g : Ends E V} {c : Ends E Bool}
    {p : List (Signed E)} {y z : V × Bool}

theorem Chain.loss (h : Chain (before g c) (after g c) y p z)
    (u : Signed E → Option Bool) (x : V) (b : Bool) :
    |total g c x (paint u b p) - value b * mark x y + value (last u b p) * mark x z| ≤
      2 * charges g x u p := by
  induction h generalizing b with
  | nil => simp [paint,last,total,charges]
  | @cons a p z h ih =>
    let d := advance u a b
    have hh := total_flip g c x d [a]
    simp only [total,flip,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hh
    change contribution g c x a.1.1 (d == a.2) = value d * contribution g c x a.1.1 a.2 at hh
    rw [one_mark] at hh
    change |contribution g c x a.1.1 (d == a.2) + total g c x (paint u d p) -
      value b * mark x (before g c a) + value (last u d p) * mark x z| ≤
        2 * (cost g x u a + charges g x u p)
    have hc : |(value d - value b) * mark x (before g c a)| ≤ 2 * cost g x u a :=
      advance_cost _ _ _ _ _ _
    rw [hh]
    have hi := abs_le.mp (ih d)
    have ht := abs_le.mp hc
    exact abs_le.mpr ⟨by linarith only [hi.1,ht.1], by linarith only [hi.2,ht.2]⟩

theorem Circuit.loss (h : Circuit (before g c) (after g c) p)
    (u : Signed E → Option Bool) (x : V) :
    |total g c x (circuitPaint u p)| ≤ 2 * charges g x u p := by
  obtain ⟨z,hz⟩ := h.2.2
  have hh := hz.loss u x (last u true p)
  rwa [last_fixed,sub_add_cancel] at hh

end LinearArboricity.Signs
