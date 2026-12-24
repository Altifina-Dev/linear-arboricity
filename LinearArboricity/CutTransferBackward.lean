import LinearArboricity.CutTransferPassage

/-! The selected arcs on the paths from the exits to the entries. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

variable {U I : Type*} [Fintype U] [Fintype I] {E : U → U → Prop}
    {x y : U} {A : Finset (U × U)} {f : U → Bool} {P : List U}

omit [Fintype U] in
theorem backward {x y : I → U} {S : Finset U} {k : ℕ} (R : I → ℕ → U)
    (hx : ∀ i, R i 0 = x i) (hy : ∀ i, R i (k+1) = y i)
    (he : ∀ i j, j ≤ k → E (R i j) (R i (j+1)))
    (hs : ∀ u ∈ S, ∃ i j, j ≤ k+1 ∧ R i j = u)
    (hn : S.card = k * Fintype.card I) :
    ∃ B, Passage E S x y B ∧ B.card ≤ S.card + Fintype.card I := by
  let step (p : I × Fin (k+1)) := (R p.1 p.2.val, R p.1 (p.2.val+1))
  let B := univ.image step
  have hb (i : I) (j : ℕ) (hj : j ≤ k) : (R i j, R i (j+1)) ∈ B :=
    mem_image.mpr ⟨(i,⟨j,Nat.lt_succ.mpr hj⟩),mem_univ _,rfl⟩
  have hc f (hf : Constant B f) (i : I) (j : ℕ) (hj : j ≤ k+1) : f (R i j) = f (x i) := by
    induction j with
    | zero => rw [hx]
    | succ j ih =>
      exact (hf _ _ (hb i j (by omega))).symm.trans (ih (by omega))
  refine ⟨B, ⟨?_,?_,?_,?_,?_,?_,?_⟩, ?_⟩
  · intro a b hab
    obtain ⟨⟨i,j⟩,_,hh⟩ := mem_image.mp hab
    rw [← (Prod.mk.inj hh).1, ← (Prod.mk.inj hh).2]
    exact he i j.val (Nat.le_of_lt_succ j.isLt)
  · intro u hu
    obtain ⟨i,j,hj,rfl⟩ := hs u hu
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact Or.inr ⟨_,hb i j (Nat.le_of_lt_succ hj)⟩
    · exact Or.inl ⟨i,(hy i).symm⟩
  · intro u hu
    obtain ⟨i,j,hj,rfl⟩ := hs u hu
    cases j with
    | zero => exact Or.inl ⟨i,(hx _).symm⟩
    | succ j => exact Or.inr ⟨_,hb i j (by omega)⟩
  · intro i
    rw [← hx]
    exact ⟨_,hb i 0 (Nat.zero_le _)⟩
  · intro i
    rw [← hy]
    exact ⟨_,hb i k le_rfl⟩
  · intro f hf i
    rw [← hy]
    exact (hc f hf i _ le_rfl).symm
  · intro f hf u hu
    obtain ⟨i,j,hj,rfl⟩ := hs u hu
    exact ⟨i,hc f hf i j hj⟩
  · refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,hn]
    exact le_of_eq (by ring)

end LinearArboricity.Cut.Router
