import LinearArboricity.Independent

/-! Flips at marked departures in §9.1.2. A new bit applies until the
next mark. Around a circuit take the last marked bit as the initial bit. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v}

def advance (u : Signed E → Option Bool) (a : Signed E) (b : Bool) := (u a).getD b

def last (u : Signed E → Option Bool) (b : Bool) : List (Signed E) → Bool
  | [] => b
  | a :: p => last u (advance u a b) p

def paint (u : Signed E → Option Bool) (b : Bool) : List (Signed E) → List (Signed E)
  | [] => []
  | a :: p => (a.1,advance u a b == a.2) :: paint u (advance u a b) p

def circuitPaint (u : Signed E → Option Bool) (p : List (Signed E)) :=
  paint u (last u true p) p

theorem last_cases (u : Signed E → Option Bool) (p : List (Signed E)) :
    (∀ b, last u b p = b) ∨ ∀ a b, last u a p = last u b p := by
  induction p with
  | nil => exact Or.inl (fun _ => rfl)
  | cons a p ih =>
    rcases ih with h | h
    · cases hu : u a
      · left; simp [last,advance,hu,h]
      · right; simp [last,advance,hu]
    · exact Or.inr fun _ _ => h _ _

theorem last_fixed (u : Signed E → Option Bool) (p : List (Signed E)) :
    last u (last u true p) p = last u true p := by
  rcases last_cases u p with h | h
  · exact h _
  · exact h _ _

theorem paint_project (u : Signed E → Option Bool) (p : List (Signed E)) (b : Bool) :
    project (paint u b p) = project p := by
  induction p generalizing b with
  | nil => rfl
  | cons a p ih => exact congrArg (List.cons a.1.1) (ih _)

noncomputable def cost (g : Ends E V) (x : V)
    (u : Signed E → Option Bool) (a : Signed E) : ℤ :=
  if tail g a.1 = x ∧ (u a).isSome then 1 else 0

noncomputable def charges (g : Ends E V) (x : V)
    (u : Signed E → Option Bool) (p : List (Signed E)) : ℤ :=
  (p.map (cost g x u)).sum

theorem advance_cost (g : Ends E V) (c : Ends E Bool) (x : V)
    (u : Signed E → Option Bool) (a : Signed E) (b : Bool) :
    |(value (advance u a b) - value b) * mark x (before g c a)| ≤ 2 * cost g x u a := by
  by_cases hx : tail g a.1 = x
  · cases h : u a with
    | none => simp [cost,h,advance]
    | some t =>
      simp only [advance,cost,mark,before,h,hx]
      cases t <;> cases b <;> cases (c a.1.1 a.1.2 == a.2) <;> decide
  · simp [cost,mark,before,hx]

end LinearArboricity.Signs
