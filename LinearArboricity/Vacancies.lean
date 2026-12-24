import LinearArboricity.BinOrientation
import LinearArboricity.MergeLeaves

/-! Insert all vacancies at one additional vertex. Vacancies are actual
positions, so both copies of every vertex have exactly the desired size. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v w
variable {V : Type u} {E : Type v} {C : Type w} [Fintype E] [Fintype V] [Fintype C]
    {g : Ends E V} {cat : Ends E C} {k : ℕ}

abbrev Holes (g : Ends E V) (k : ℕ) := Σ x : V, Fin (2*k - degree g univ x)

abbrev Full (g : Ends E V) (k : ℕ) := E ⊕ Holes g k

def filled (g : Ends E V) (k : ℕ) : Ends (Full g k) (Option V)
  | .inl e, b => some (g e b)
  | .inr p, false => some p.1
  | .inr _, true => none

def marked (g : Ends E V) (k : ℕ) (cat : Ends E C) : Ends (Full g k) (Option C)
  | .inl e, b => some (cat e b)
  | .inr _, _ => none

omit [Fintype V] in
theorem inc_filled (e : E) (x : V) :
    inc (filled g k) (.inl e) (some x) = inc g e x := by simp [inc,filled]

omit [Fintype V] in
theorem inc_hole (p : Holes g k) (x : V) :
    inc (filled g k) (.inr p) (some x) = if p.1 = x then 1 else 0 := by
  simp [inc,filled]

theorem holes (g : Ends E V) (k : ℕ) (x : V) :
    (∑ p : Holes g k, if p.1 = x then 1 else 0) = 2*k - degree g univ x := by
  rw [Fintype.sum_sigma,sum_eq_single x]
  · simp
  · intro y _ h
    simp [h]
  · simp

theorem degree_filled (hd : ∀ x, degree g univ x ≤ 2*k) (x : V) :
    degree (filled g k) univ (some x) = 2*k := by
  rw [degree,Fintype.sum_sum_type]
  simp only [inc_filled,inc_hole,holes]
  exact Nat.add_sub_of_le (hd x)

theorem even_filled (hd : ∀ x, degree g univ x ≤ 2*k) :
    EvenAt (filled g k) univ := by
  let P := fun y : Option V => y = none
  have he : merge P none (filled g k) = filled g k := by
    funext e b
    simp [merge,P]
    exact Eq.symm
  rw [← he]
  apply merge_even (P := P) rfl
  rintro (_|y) hy
  · exact (hy rfl).elim
  exact ⟨k,degree_filled hd y⟩

end LinearArboricity.Signs
