import LinearArboricity.CountStart

/-! Small-family estimates down the nonterminal part of the tree. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Scale Payment

universe u

variable {V J I W : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype W]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {x : W → Bool} {N k q t : ℝ} {d K n : ℕ} {D : J → Task V K} {X : Finset V}
    {A : J → I → V → ℕ} {B : J → I × Bool → V → ℕ}

open Body Waiting

variable {M : J → V → ℕ} {r : ℕ}

def FamilyBook (D : J → Task V K) (M : J → V → ℕ) (d n : ℕ)
    (A : J → I → V → ℕ) (k : ℝ) :=
  ∀ i (P : Finset J), P.card ≤ n →
    TagTest.Halves 12 (∑ j ∈ P, weight d (D j).J) (fun v => ∑ j ∈ P, startDensity K M j v)
      k (family A k P i)

omit [Fintype I] [Fintype J] in
theorem FamilyBook.start (hk : 0 < (K:ℝ)) (hm : ∀ j i v, A j i v = M j v) :
    FamilyBook D M d n A K := by
  intro i P _
  have hh : family A K P i = fun v => ∑ j ∈ P, startDensity K M j v := by
    ext v
    simp [family,density,startDensity,hm]
  rw [hh]
  exact .start hk

omit [Fintype I] [Fintype J] in
theorem FamilyBook.step (p : FamilyBook D M d n A k)
    (h : Counts T name bit x A B)
    (a : Families T name bit (fun j => weight d (D j).J) k 12 n x) :
    FamilyBook D M d n B (k/2) := by
  rintro ⟨i,b⟩ P hP
  exact (p i P hP).step (h.square a i b hP)

end LinearArboricity.Fragments
