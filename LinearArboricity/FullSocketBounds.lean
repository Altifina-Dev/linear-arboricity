import LinearArboricity.FullSocketSum

/-! A class and a site each meet two copies. The rounding error is
less than one at each copy. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Balance Potential

universe u v w

variable {V : Type u} {C : Type v} {E : Type w}
    {s : Spec V} {S : Bag V} {o z : Dir V} {T : Finset E}
    {α : ℝ} {a : Bool → E → C} {u : C → V}
    {f : E → ℝ} {b : E → Bool}

theorem row_piece (s : Spec V) (S : Bag V) (b : Dir V) (j : Bool) (v : V) :
    row s (piece S b j) v = piece (row s S v) b j := by
  ext
  simp [row,piece,and_comm,and_assoc]

theorem col_piece (s : Spec V) (S : Bag V) (b : Dir V) (j : Bool) (c : Sym2 V) :
    col s (piece S b j) c = piece (col s S c) b j := by
  ext
  simp [col,piece,and_comm,and_assoc]

theorem atRow_piece (s : Spec V) (S : Bag V) (o b : Dir V) (j : Bool) (v : V) (i : Bool) :
    atRow s (piece S b j) o v i = piece (atRow s S o v i) b j := by
  ext
  simp [atRow,row,piece,and_left_comm,and_comm,and_assoc]

theorem atCol_piece (s : Spec V) (S : Bag V) (o b : Dir V) (j : Bool) (c : Sym2 V) (i : Bool) :
    atCol s (piece S b j) o c i = piece (atCol s S o c i) b j := by
  ext
  simp [atCol,col,piece,and_left_comm,and_comm,and_assoc]

theorem piece_upper (a : ∀ i, Fair (piece S o i) (fun _ => α) z) (j : Bool) :
    ((piece S z j).card : ℝ) ≤ share α j * S.card + 2 := by
  have hh (i : Bool) := (abs_lt.mp (a i j)).2
  have hb (i : Bool) : piece (piece S o i) z j = piece (piece S z j) o i := by
    ext
    simp [piece,and_left_comm,and_comm]
  have ht (i : Bool) : target (piece S o i) (fun _ => α) j =
      share α j * (piece S o i).card := target_const (fun _ _ => rfl) _
  simp_rw [ht,hb] at hh
  conv_lhs => rw [← piece_count (piece S z j) o]
  conv_rhs => rw [← piece_count S o]
  push_cast
  linarith only [hh false,hh true]

theorem Evenly.small {p : ℝ} (h : Evenly s S o α z) (hp : Small s S p)
    (ha : 0 ≤ α ∧ α ≤ 1) (j : Bool) :
    Small s (piece S z j) (share α j * p + 2) := by
  constructor
  · intro v
    rw [row_piece]
    exact (piece_upper (h.site v) j).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hp.site v) (share_pos ha j)) _)
  · intro c
    rw [col_piece]
    exact (piece_upper (h.cls c) j).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hp.cls c) (share_pos ha j)) _)

end LinearArboricity.Sockets
