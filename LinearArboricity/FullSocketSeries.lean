import LinearArboricity.FullSocketFill

/-! The socket sets of the successive stages and of the remainder
are a partition of the initial set. -/

open Finset
open scoped Classical

namespace LinearArboricity.Sockets
open Balance

universe u v
variable {V : Type u} {S T : Bag V} {n : ℕ} {R : Fin n → Bag V}

def Series (S T : Bag V) (R : Fin n → Bag V) :=
  Distribution S (fun i : Option (Fin n) => i.elim T R)

theorem Series.done (S : Bag V) : Series S S Fin.elim0 := by
  refine ⟨?_,fun e he => ⟨none,he,?_⟩⟩
  · rintro (_|i)
    · exact Subset.refl S
    · exact Fin.elim0 i
  · rintro (_|i) _
    · rfl
    · exact Fin.elim0 i

theorem Series.add {z : Dir V} (h : Series (piece S z false) T R) :
    Series S T (Fin.cons (piece S z true) R) := by
  let j : Option (Fin n) → Option (Fin (n+1)) := Option.map Fin.succ
  let R' := fun i : Option (Fin (n+1)) => i.elim T (Fin.cons (piece S z true) R)
  have old (i) : R' (j i) = i.elim T R := by
    cases i <;> simp [j,R']
  have new : R' (some 0) = piece S z true := by simp [R']
  have either (i : Option (Fin (n+1))) : i = some 0 ∨ ∃ l, i = j l := by
    cases i with
    | none => exact Or.inr ⟨none,rfl⟩
    | some i =>
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨some i,rfl⟩
  have tail : Distribution (piece S z false) (R' ∘ j) := by
    rw [show R' ∘ j = fun i => i.elim T R from funext old]
    exact h
  change Distribution S R'
  refine ⟨?_,?_⟩
  · intro i
    rcases either i with rfl|⟨l,rfl⟩
    · rw [new]
      exact filter_subset _ _
    · exact (tail.sub l).trans (filter_subset _ _)
  · intro e he
    cases hz : z e with
    | false =>
      obtain ⟨l,hl,hu⟩ := tail.once e (mem_filter.mpr ⟨he,hz⟩)
      refine ⟨j l,hl,?_⟩
      intro i hi
      rcases either i with rfl|⟨k,rfl⟩
      · simp [new,piece,hz] at hi
      · exact congrArg j (hu k hi)
    | true =>
      refine ⟨some 0,by simp [new,piece,he,hz],?_⟩
      intro i hi
      rcases either i with rfl|⟨k,rfl⟩
      · rfl
      · have : z e = false := (mem_filter.mp (tail.sub k hi)).2
        simp [hz] at this

end LinearArboricity.Sockets
