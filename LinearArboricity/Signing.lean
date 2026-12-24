import LinearArboricity.Pieces
import LinearArboricity.Tour

/-! Signs along an Euler circuit, §3. A state consists of a vertex and
the contribution on departure. A signed dart also records its edge sign. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v}

abbrev Signed (E : Type v) := Dart E × Bool

def value (b : Bool) : ℤ := if b then 1 else -1

def factor (c : Ends E Bool) (e : E) : ℤ := -(value (c e false) * value (c e true))

def before (g : Ends E V) (c : Ends E Bool) (a : Signed E) : V × Bool :=
  (tail g a.1, c a.1.1 a.1.2 == a.2)

def after (g : Ends E V) (c : Ends E Bool) (a : Signed E) : V × Bool :=
  (head g a.1, c a.1.1 (!a.1.2) != a.2)

theorem one_dart (g : Ends E V) (c : Ends E Bool) (a : Dart E) (b : Bool) :
    ∃ (s r : Bool), before g c (a,s) = (tail g a,b) ∧ after g c (a,s) = (head g a,r) ∧
      value r = value b * factor c a.1 := by
  refine ⟨c a.1 a.2 == b, (after g c (a, c a.1 a.2 == b)).2, ?_, rfl, ?_⟩
  · cases h : c a.1 a.2 <;> cases b <;> simp [before,h]
  · rcases a with ⟨e,i⟩
    cases i <;> cases b <;> cases h : c e false <;> cases h' : c e true <;>
      simp [after, factor, value,h,h']

def project (p : List (Signed E)) := p.map (fun a => a.1.1)

variable {g : Ends E V} {x y : V} {l : List (Dart E)}

theorem Route.assign (h : Route g x l y) (c : Ends E Bool) (b : Bool) :
    ∃ (r : Bool) (p : List (Signed E)),
      Chain (before g c) (after g c) (x,b) p (y,r) ∧ project p = used l ∧
        value r = value b * ((used l).map (factor c)).prod := by
  induction h generalizing b with
  | nil => exact ⟨b, [], .nil _, rfl, by simp⟩
  | @cons a l y h ih =>
    obtain ⟨s,t,hs,ht,hf⟩ := one_dart g c a b
    obtain ⟨r,p,hp,he,hv⟩ := ih t
    refine ⟨r,(a,s) :: p,?_,?_,?_⟩
    · rw [← hs]
      exact .cons (by rwa [ht])
    · change a.1 :: project p = _
      rw [he, used_cons]
    · rw [hv, hf, used_cons, List.map_cons, List.prod_cons, mul_assoc]

variable {c : Ends E Bool} {p : List (Signed E)} {a b : V × Bool}

theorem Chain.forget (h : Chain (before g c) (after g c) a p b) :
    Route g a.1 (p.map Prod.fst) b.1 := by
  induction h with
  | nil => exact .nil _
  | @cons e p z h ih => exact Route.cons (a := e.1) ih

end LinearArboricity.Signs
