import LinearArboricity.CutTransferCycles

/-! Swapping the successors of two points in different permutation cycles merges their cycles. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

variable {I U : Type*} [Fintype I] {k : ℕ} {a b : I} {p : Perm I}

def Same (p : Perm I) (a b : I) := ∀ f : I → Bool, (∀ i, f i = f (p i)) → f a = f b

theorem single_exception (p : Perm I) (a : I) (f : I → Bool) (g : I → Bool)
    (hg : ∀ i, g i = g (p i))
    (hf : ∀ i, i ≠ a → g i = g a → f i = f (p i)) : f a = f (p a) := by
  let L (i : I) := if g i = g a then (f i).toNat else 0
  have he := Equiv.sum_comp p L
  rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add univ L (mem_univ a)] at he
  have hh : ∑ i ∈ univ.erase a, L (p i) = ∑ i ∈ univ.erase a, L i := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hne := (mem_erase.mp hi).1
    unfold L
    rw [← hg i]
    split
    · rename_i h
      rw [hf i hne h]
    · rfl
  rw [hh] at he
  have ha := Nat.add_left_cancel he
  simp only [L, ← hg a, ↓reduceIte] at ha
  cases h₁ : f a <;> cases h₂ : f (p a) <;> simp [h₁,h₂] at ha ⊢

theorem merge (h : ¬ Same p a b) (f : I → Bool)
    (hf : ∀ i, f i = f ((swap a b).trans p i)) :
    f a = f b ∧ ∀ i, f i = f (p i) := by
  unfold Same at h
  push_neg at h
  obtain ⟨g,hg,hne⟩ := h
  have hu := single_exception p a f g hg (fun i hi he ↦ by
    have hi' : i ≠ b := fun h ↦ hne (he.symm.trans (congrArg g h))
    simpa [swap_apply_of_ne_of_ne hi hi'] using hf i)
  have hv : f b = f (p a) := by simpa using hf b
  have hab := hu.trans hv.symm
  refine ⟨hab, fun i ↦ ?_⟩
  by_cases hi : i = a
  · exact hi ▸ hu
  by_cases hj : i = b
  · subst i
    exact hab.symm.trans (by simpa using hf a)
  simpa [swap_apply_of_ne_of_ne hi hj] using hf i

noncomputable def flipped (a b : I) (s : Bool) : Perm I := if s then swap a b else Equiv.refl _

theorem setting (p : Perm I) (a b : I) :
    ∃ s : Bool, let q := (flipped a b s).trans p
      Same q a b ∧ ∀ c, Same p a c → Same q a c := by
  by_cases h : Same p a b
  · exact ⟨false,h,fun _ hi ↦ hi⟩
  · exact ⟨true, fun f hf ↦ (merge h f hf).1, fun _ hi f hf ↦ hi f (merge h f hf).2⟩

end LinearArboricity.Cut.Router
