import LinearArboricity.CutTransferAlong

/-! The selected arcs along the simultaneous prescribed connections. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

variable {U I : Type*} [Fintype U] [Fintype I] {E : U → U → Prop}
    {x y : U} {A : Finset (U × U)} {f : U → Bool} {P : List U}

structure Passage (E : U → U → Prop) (S : Finset U) (x y : I → U) (A : Finset (U × U)) :
    Prop where
  respects : Respects A E
  out : ∀ u ∈ S, (∃ i, y i = u) ∨ ∃ v, (u,v) ∈ A
  into : ∀ u ∈ S, (∃ i, x i = u) ∨ ∃ v, (v,u) ∈ A
  start : ∀ i, ∃ v, (x i,v) ∈ A
  finish : ∀ i, ∃ v, (v,y i) ∈ A
  equal : ∀ f, Constant A f → ∀ i, f (x i) = f (y i)
  cover : ∀ f, Constant A f → ∀ u ∈ S, ∃ i, f u = f (x i)

omit [Fintype U] in
theorem forward {x y : I → U} {L : I → List (Finset U)} {P : I → List U}
    (h : Complete E x y L P) :
    ∃ A, Passage E (occupied x y P) x y A ∧ A.card + Fintype.card I ≤ (occupied x y P).card := by
  let W (i : I) := along (x i) (y i) (P i)
  let A := univ.biUnion W
  have hw (i) : W i ⊆ A := fun _ h ↦ mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  have he (f) (hf : Constant A f) (i : I) (u : U) (hu : u ∈ x i :: (P i ++ [y i])) :
      f u = f (x i) := along_const (P := P i) (y := y i)
    (fun _ _ h ↦ hf _ _ (hw i h)) u hu
  refine ⟨A, ⟨?_,?_,?_,?_,?_,?_,?_⟩, ?_⟩
  · intro u v huv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp huv
    exact along_respects (h.1 i).2.2 _ _ hi
  · intro u hu
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
    rw [List.mem_toFinset, ← List.cons_append, List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨v,hv⟩ := along_out _ (y i) _ u hi
      exact Or.inr ⟨v,hw i hv⟩
    · exact Or.inl ⟨i,(List.mem_singleton.mp hi).symm⟩
  · intro u hu
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
    rw [List.mem_toFinset, List.mem_cons] at hi
    rcases hi with hi | hi
    · exact Or.inl ⟨i,hi.symm⟩
    obtain ⟨v,hv⟩ := along_in (x i) _ _ u hi
    exact Or.inr ⟨v,hw i hv⟩
  · intro i
    obtain ⟨v,hv⟩ := along_out (x i) (y i) (P i) (x i) (by simp)
    exact ⟨v,hw i hv⟩
  · intro i
    obtain ⟨v,hv⟩ := along_in (x i) (y i) (P i) (y i) (by simp)
    exact ⟨v,hw i hv⟩
  · exact fun f hf i ↦ (he f hf i _ (by simp)).symm
  · intro f hf u hu
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
    exact ⟨i,he f hf i _ (List.mem_toFinset.mp hi)⟩
  · rw [h.count]
    have hn : Fintype.card I = ∑ _ : I, 1 := by simp
    rw [hn]
    refine le_trans (Nat.add_le_add_right card_biUnion_le _) ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← route_length (h.1 i).1]
    exact Nat.add_le_add_right (along_bound _ _ _) 1

end LinearArboricity.Cut.Router
