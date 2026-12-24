import LinearArboricity.Signing

/-! Each lifted state can occur at most once as a departure in an erased
piece. Contributions telescope even when both ends of a loop coincide. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v}

noncomputable def mark (x : V) (w : V × Bool) : ℤ := if w.1 = x then value w.2 else 0

noncomputable def contribution (g : Ends E V) (c : Ends E Bool) (x : V) (e : E) (s : Bool) : ℤ :=
  (if g e false = x then value (c e false) * value s else 0) +
  (if g e true = x then value (c e true) * value s else 0)

noncomputable def total (g : Ends E V) (c : Ends E Bool) (x : V) (p : List (Signed E)) : ℤ :=
  (p.map fun a => contribution g c x a.1.1 a.2).sum

theorem val_eq (a b : Bool) : value (a == b) = value a * value b := by
  cases a <;> cases b <;> decide

theorem val_ne (a b : Bool) : value (a != b) = -(value a * value b) := by
  cases a <;> cases b <;> decide

theorem one_mark (g : Ends E V) (c : Ends E Bool) (x : V) (a : Signed E) :
    contribution g c x a.1.1 a.2 = mark x (before g c a) - mark x (after g c a) := by
  rcases a with ⟨⟨e,b⟩,s⟩
  cases b <;> simp only [contribution, mark, before, after, head, tail, Bool.not_false,
    Bool.not_true, val_eq, val_ne] <;> split_ifs <;> omega

variable {g : Ends E V} {c : Ends E Bool} {p : List (Signed E)} {a b : V × Bool}

theorem Chain.total_eq (h : Chain (before g c) (after g c) a p b) (x : V) :
    total g c x p = mark x a - mark x b := by
  induction h with
  | nil => simp [total]
  | @cons e p y h ih =>
    change contribution g c x e.1.1 e.2 + total g c x p = _
    rw [one_mark, ih]
    omega

noncomputable def leaves (g : Ends E V) (x : V) (p : List (Signed E)) :=
  (p.filter fun a => tail g a.1 = x).length

theorem at_most_two (h : (p.map (before g c)).Nodup) (x : V) :
    leaves g x p ≤ 2 := by
  let L := (p.map (before g c)).filter fun a => a.1 = x
  have he : leaves g x p = L.length := by
    unfold L
    rw [List.filter_map, List.length_map]
    rfl
  have hs : L.toFinset ⊆ {(x,true), (x,false)} := by
    rintro ⟨y,d⟩ hy
    have hh := (List.mem_filter.mp (List.mem_toFinset.mp hy)).2
    have hxy : y = x := of_decide_eq_true hh
    cases d <;> simp [hxy]
  have hn : L.Nodup := h.filter _
  rw [he, ← List.toFinset_card_of_nodup hn]
  exact (card_le_card hs).trans (by simp)

end LinearArboricity.Signs
