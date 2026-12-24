import LinearArboricity.CutTransferHamilton

/-! Arcs of a path with prescribed ends and their coverage properties. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

variable {U I : Type*} [Fintype U] [Fintype I] {E : U → U → Prop}
    {x y : U} {A : Finset (U × U)} {f : U → Bool} {P : List U}

noncomputable def along (x y : U) : List U → Finset (U × U)
  | [] => {(x,y)}
  | z :: P => insert (x,z) (along z y P)

omit [Fintype U] in
theorem along_bound (x y : U) (P : List U) : (along x y P).card ≤ P.length+1 := by
  induction P generalizing x with
  | nil => simp [along]
  | cons z P ih =>
    rw [along,List.length_cons]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (ih z) 1)

omit [Fintype U] in
theorem along_respects (h : (x :: (P ++ [y])).IsChain E) : Respects (along x y P) E := by
  induction P generalizing x with
  | nil =>
    intro a b hab
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp hab)
    simpa using h
  | cons z P ih =>
    obtain ⟨he,hp⟩ := List.isChain_cons_cons.mp h
    intro a b hab
    rw [along,mem_insert] at hab
    rcases hab with hab | hab
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hab
      exact he
    · exact ih hp a b hab

omit [Fintype U] in
theorem along_out (x y : U) (P : List U) : ∀ a ∈ x :: P, ∃ b, (a,b) ∈ along x y P := by
  induction P generalizing x with
  | nil => simp [along]
  | cons z P ih =>
    intro a ha
    rw [along]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨z,mem_insert_self _ _⟩
    obtain ⟨b,hb⟩ := ih z a ha
    exact ⟨b,mem_insert_of_mem hb⟩

omit [Fintype U] in
theorem along_in (x y : U) (P : List U) : ∀ b ∈ P ++ [y], ∃ a, (a,b) ∈ along x y P := by
  induction P generalizing x with
  | nil => simp [along]
  | cons z P ih =>
    intro b hb
    rw [along]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨x,mem_insert_self _ _⟩
    obtain ⟨a,ha⟩ := ih z b hb
    exact ⟨a,mem_insert_of_mem ha⟩

omit [Fintype U] in
theorem along_const (h : Constant (along x y P) f) : ∀ a ∈ x :: (P ++ [y]), f a = f x := by
  induction P generalizing x with
  | nil =>
    have he := h x y (by simp [along])
    simp [he]
  | cons z P ih =>
    rw [along] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · exact (ih (x := z) (fun u v huv ↦ h u v (mem_insert_of_mem huv)) a ha).trans
        (h x z (mem_insert_self _ _)).symm

end LinearArboricity.Cut.Router
