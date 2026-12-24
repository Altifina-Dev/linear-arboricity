import LinearArboricity.Projection

/-! Computing the two incidence bounds on copy tests directly
from the projection. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

variable {F : SimpleGraph C} {ι : C → V} {X : Finset V} {n : C → ℝ} {i j : C}

omit [Fintype V] in
theorem at_copy (h : e ∈ atCopy F ι i) : ∃ j ∈ F.neighborFinset i, edge ι i j = e :=
  mem_image.mp h

attribute [local instance 2500] symDec

omit [Fintype V] in
theorem Projection.ends (h : Projection H E F ι) {k : C} (he : e ∈ atCopy F ι i)
    (he' : e ∈ atCopy F ι k) (hi : ι i = ι k) : i = k := by
  obtain ⟨j,hj,hej⟩ := at_copy he
  obtain ⟨l,hl,hel⟩ := at_copy he'
  apply h.unique i j k l ((mem_neighborFinset _ _ _).mp hj)
    ((mem_neighborFinset _ _ _).mp hl) hi
  rcases Sym2.eq_iff.mp (hej.trans hel.symm) with h' | h'
  · exact h'.2
  · exact h'.2.trans (hi.symm.trans h'.1)

omit [Fintype V] in
theorem Projection.count (h : Projection H E F ι) (hd : ∀ i, F.degree i ≤ D) :
    Counts D (atCopy F ι) 2 := by
  refine ⟨fun i => (h.card i).trans_le (hd i),fun e => ?_⟩
  apply le_trans _ (show (e.toFinset.card : ℝ) ≤ 2 by
    rw [Sym2.card_toFinset]
    split <;> norm_num)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn ι
  · intro i hi
    obtain ⟨j,_,rfl⟩ := at_copy (mem_filter.mp hi).2
    exact Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl))
  · intro i hi k hk hi'
    exact h.ends (mem_filter.mp hi).2 (mem_filter.mp hk).2 hi'

end LinearArboricity.Splitting
