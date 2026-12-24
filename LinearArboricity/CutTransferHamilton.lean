import LinearArboricity.CutTransferMerge

/-! A spanning permutation with no nonconstant invariant function is a Hamilton cycle. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

variable {U I : Type*} [Fintype U] [Fintype I] {E : U → U → Prop}
    {x y : U} {A : Finset (U × U)} {f : U → Bool} {P : List U}

def Hamilton (E : U → U → Prop) :=
  ∃ p : Perm U, (∀ x, E x (p x)) ∧ ∀ x y, ∃ n : ℕ, (p^n) x = y

def Respects (A : Finset (U × U)) (E : U → U → Prop) :=
  ∀ x y, (x,y) ∈ A → E x y

def Constant (A : Finset (U × U)) (f : U → Bool) :=
  ∀ x y, (x,y) ∈ A → f x = f y

theorem same_orbit (p : Perm U) (x y : U) (h : Same p x y) :
    ∃ n : ℕ, (p^n) x = y := by
  let S := univ.filter fun z ↦ ∃ n : ℕ, (p^n) x = z
  have he (z) : z ∈ S ↔ ∃ n : ℕ, (p^n) x = z := by simp [S]
  have hx : x ∈ S := (he x).mpr ⟨0,by simp⟩
  have hs : S.image p ⊆ S := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨n,rfl⟩ := (he u).mp hu
    exact (he _).mpr ⟨n+1,by rw [pow_succ']; rfl⟩
  have hh : S.image p = S := eq_of_subset_of_card_le hs
    (card_image_of_injective S p.injective).ge
  have hi : ∀ i, decide (i ∈ S) = decide (p i ∈ S) := by
    intro i
    have hu : p i ∈ S ↔ i ∈ S := by
      conv => lhs; rw [← hh]
      constructor
      · intro hv
        obtain ⟨u,hu,hui⟩ := mem_image.mp hv
        exact p.injective hui ▸ hu
      · exact mem_image_of_mem p
    simp [hu]
  exact (he y).mp (by simpa [hx] using h (fun i ↦ decide (i ∈ S)) hi)

theorem hamilton_of_arcs (ha : A.card ≤ Fintype.card U)
    (he : Respects A E) (ho : ∀ x, ∃ y, (x,y) ∈ A) (hi : ∀ y, ∃ x, (x,y) ∈ A)
    (hc : ∀ f, Constant A f → ∀ x y, f x = f y) : Hamilton E := by
  choose p hp using ho
  have hh : (univ.image fun x ↦ (x,p x)) = A := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨x, _, rfl⟩ := mem_image.mp hz
      exact hp x
    · rw [card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1),card_univ]
      exact ha
  have hu (x y) (h : (x,y) ∈ A) : p x = y := by
    rw [← hh] at h
    obtain ⟨u, _, he⟩ := mem_image.mp h
    exact (congrArg p (Prod.mk.inj he).1.symm).trans (Prod.mk.inj he).2
  have hs : Function.Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := hi y
    exact ⟨x,hu x y hx⟩
  let q := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨q,fun x ↦ he _ _ (hp x),fun x y ↦ same_orbit q x y ?_⟩
  intro f hf
  exact hc f (fun a b hab ↦ (hf a).trans (congrArg f (hu _ _ hab))) x y

end LinearArboricity.Cut.Router
