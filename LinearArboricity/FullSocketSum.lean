import LinearArboricity.FullSocket
import LinearArboricity.BinCapacity

/-! Simultaneous rounding of class totals, vertex totals and the
original bins. Each socket is an arc from a vertex to a class or
from a class to a vertex, according to its assigned direction. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Balance Potential

universe u v w

variable {V : Type u} {C : Type v} {E : Type w}
    {s : Spec V} {S : Bag V} {o z : Dir V} {T : Finset E}
    {α : ℝ} {a : Bool → E → C} {u : C → V}
    {f : E → ℝ} {b : E → Bool}

theorem piece_both (T : Finset E) (S : Bag V) (w : E ⊕ Sym2 V → Bool) (j : Bool) :
    piece (T.disjSum S) w j =
      (piece T (w ∘ Sum.inl) j).disjSum (piece S (w ∘ Sum.inr) j) := by
  ext e
  cases e <;> simp [piece]

theorem both (T : Finset E) (S : Bag V) (w : E ⊕ Sym2 V → Bool)
    (j : Bool) :
    ((piece (T.disjSum S) w j).card : ℝ) =
      (piece T (w ∘ Sum.inl) j).card + ((piece S (w ∘ Sum.inr) j).card : ℝ) := by
  rw [piece_both,card_disjSum,Nat.cast_add]

theorem target_both (T : Finset E) (S : Bag V) (f : E → ℝ) (α : ℝ) (j : Bool) :
    target (T.disjSum S) (Sum.elim f (fun _ => α)) j =
      target T f j + share α j * S.card := by
  rw [target_sum,target_sum,Finset.sum_disjSum]
  simp [mul_comm]

theorem left_fair {w : E ⊕ Sym2 V → Bool}
    (h : Fair (T.disjSum (∅ : Bag V)) (Sum.elim f (fun _ => α)) w) :
    Fair T f (w ∘ Sum.inl) := by
  intro j
  have hh := h j
  rw [both,target_both] at hh
  simpa [piece] using hh

theorem right_fair {w : E ⊕ Sym2 V → Bool}
    (h : Fair ((∅ : Finset E).disjSum S) (Sum.elim f (fun _ => α)) w) :
    Fair S (fun _ => α) (w ∘ Sum.inr) := by
  intro j
  have hh := h j
  rw [both,target_both] at hh
  rw [target_const (α := α) (fun _ _ => rfl)]
  simpa [piece,target_sum] using hh

end LinearArboricity.Sockets
