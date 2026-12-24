import LinearArboricity.CutTransferLayerClaim

/-! Equally sized parts of the available set and their images by one permutation. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} {A : Finset U} {m k : ℕ}

theorem templates (h : A.card = k * m) :
    ∃ S : Fin k → Finset A, (∀ i, (S i).card = m) ∧ ∀ e : Perm A,
      ∀ u : U, u ∈ A ↔ ∃! i, u ∈ ((S i).image e).image Subtype.val := by
  let f : A ≃ Fin k × Fin m := Fintype.equivOfCardEq (by simpa using h)
  let S (i : Fin k) := univ.image fun j : Fin m ↦ f.symm (i, j)
  refine ⟨S, fun i ↦ ?_, fun e u ↦ ?_⟩
  · have hinj : Function.Injective (fun j : Fin m ↦ f.symm (i, j)) :=
      fun x y h ↦ (Prod.mk.inj (f.symm.injective h)).2
    rw [show S i = univ.image (fun j : Fin m ↦ f.symm (i, j)) from rfl,
      card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  constructor
  · intro hu
    let a : A := e.symm ⟨u, hu⟩
    refine ⟨(f a).1, ?_, ?_⟩
    · have ha : a ∈ S (f a).1 := mem_image.mpr
        ⟨(f a).2, mem_univ _, by simp⟩
      have hh := mem_image_of_mem Subtype.val (mem_image_of_mem e ha)
      simpa only [a, Equiv.apply_symm_apply] using hh
    · intro i hi
      obtain ⟨x, hx, hxu⟩ := mem_image.mp hi
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      have ha : f.symm (i,j) = a := (e.eq_symm_apply).mpr (Subtype.ext hxu)
      rw [← ha, f.apply_symm_apply]
  · rintro ⟨i, hi, _⟩
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    exact x.property

end LinearArboricity.Cut
