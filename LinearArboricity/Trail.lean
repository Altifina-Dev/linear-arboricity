import LinearArboricity.Basic

/-! A multigraph specified by the two ends of each edge. Parallel edges
retain separate names, and a loop contributes two ends. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v

variable {V : Type u} {E : Type v}

abbrev Ends (E : Type v) (V : Type u) := E → Bool → V
abbrev Dart (E : Type v) := E × Bool

variable (g : Ends E V)

def tail (a : Dart E) := g a.1 a.2
def head (a : Dart E) := g a.1 (!a.2)

/-- A list of oriented edges from x to y. -/
inductive Route : V → List (Dart E) → V → Prop where
  | nil (x : V) : Route x [] x
  | cons {a : Dart E} {l : List (Dart E)} {y : V} (h : Route (head g a) l y) :
    Route (tail g a) (a :: l) y

def used (l : List (Dart E)) := l.map Prod.fst

noncomputable def vertices (x : V) (l : List (Dart E)) :=
  insert x (l.map (head g)).toFinset

noncomputable def inc (e : E) (x : V) : ℕ :=
  (if g e false = x then 1 else 0) + (if g e true = x then 1 else 0)

noncomputable def degree (S : Finset E) (x : V) := ∑ e ∈ S, inc g e x

variable {g} {x y z : V} {l r : List (Dart E)} {S : Finset E}

@[simp] theorem used_nil : used ([] : List (Dart E)) = [] := rfl
@[simp] theorem used_cons (a : Dart E) (l : List (Dart E)) :
    used (a :: l) = a.1 :: used l := rfl

@[simp] theorem used_append (l r : List (Dart E)) : used (l ++ r) = used l ++ used r := by
  simp [used]

theorem Route.append (h : Route g x l y) (h' : Route g y r z) : Route g x (l ++ r) z := by
  induction h with
  | nil => exact h'
  | cons _ ih => exact .cons (ih h')

theorem inc_dart (g : Ends E V) (a : Dart E) (x : V) :
    inc g a.1 x = (if tail g a = x then 1 else 0) + (if head g a = x then 1 else 0) := by
  rcases a with ⟨e, _ | _⟩ <;> simp [inc, tail, head, add_comm]

@[simp] theorem vertices_cons (g : Ends E V) (a : Dart E) (l : List (Dart E)) (x : V) :
    vertices g x (a :: l) = insert x (vertices g (head g a) l) := by
  simp [vertices]

theorem Route.contains (h : Route g x l y) {e : E} (he : e ∈ used l) (b : Bool) :
    g e b ∈ vertices g x l := by
  induction h with
  | nil => simp at he
  | @cons a l y h ih =>
    rw [vertices_cons]
    rcases List.mem_cons.mp he with he | he
    · subst e
      rcases a with ⟨e,c⟩
      cases c <;> cases b <;> simp [tail,head,vertices]
    · exact mem_insert_of_mem (ih he)

theorem Route.count (h : Route g x l y) (hn : (used l).Nodup) (z : V) :
    ∃ k : ℕ, degree g (used l).toFinset z + (if x = z then 1 else 0) =
      (if y = z then 1 else 0) + 2 * k := by
  induction h with
  | nil => exact ⟨0, by simp [degree]⟩
  | @cons a l y h ih =>
    rw [used_cons, List.nodup_cons] at hn
    obtain ⟨k, hk⟩ := ih hn.2
    refine ⟨k + (if tail g a = z then 1 else 0), ?_⟩
    unfold degree at hk ⊢
    rw [used_cons, List.toFinset_cons, sum_insert (by simpa using hn.1), inc_dart g a z]
    omega

theorem Route.splice (h : Route g x l y) (hz : z ∈ vertices g x l) (hr : Route g z r z) :
    ∃ t, Route g x t y ∧ (used t).Perm (used l ++ used r) := by
  induction h with
  | nil =>
    simp [vertices] at hz
    subst z
    exact ⟨r, hr, by simp⟩
  | @cons a l y h ih =>
    rw [vertices_cons, mem_insert] at hz
    rcases hz with rfl | hz
    · exact ⟨_, hr.append (.cons h), by rw [used_append]; exact List.perm_append_comm⟩
    obtain ⟨t, ht, hp⟩ := ih hz
    exact ⟨_, .cons ht, List.Perm.cons _ hp⟩

end LinearArboricity.Signs
