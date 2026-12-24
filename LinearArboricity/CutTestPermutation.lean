import LinearArboricity.CutTestUniform
import Mathlib.Logic.Equiv.Fintype

/-! A common random permutation gives uniform images of all prescribed layers. -/

open Finset Real Equiv
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] {S T : Finset U} {m : ℕ}

theorem image_permutation (h : S.card = T.card) :
    ∃ e : Perm U, S.image e = T := by
  let f : S ≃ T := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨f.extendSubtype, eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact f.extendSubtype_mem x hx
  · rw [card_image_of_injective _ f.extendSubtype.injective, h]

theorem perm_sum_eq (h : S.card = T.card) (F : Finset U → ℝ) :
    (∑ e : Perm U, F (T.image e)) = ∑ e : Perm U, F (S.image e) := by
  obtain ⟨σ, rfl⟩ := image_permutation h
  simp only [image_image]
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun e : Perm U ↦ F (S.image e))

theorem perm_sum (e : Perm U) (m : ℕ) (F : Finset U → ℝ) :
    (∑ T ∈ powersetCard m univ, F (T.image e)) = ∑ T ∈ powersetCard m univ, F T := by
  refine sum_bij' (fun T _ ↦ T.image e) (fun T _ ↦ T.image e.symm)
    (fun T h ↦ ?_) (fun T h ↦ ?_) (fun T _ ↦ ?_) (fun T _ ↦ ?_) (fun _ _ ↦ rfl)
  · exact mem_powersetCard.mpr ⟨subset_univ _,
      (card_image_of_injective _ e.injective).trans (mem_powersetCard.mp h).2⟩
  · exact mem_powersetCard.mpr ⟨subset_univ _,
      (card_image_of_injective _ e.symm.injective).trans (mem_powersetCard.mp h).2⟩
  · simp [image_image, Function.comp_def]
  · simp [image_image, Function.comp_def]

theorem perm_bound (S : Finset U) (F : Finset U → ℝ) (p : ℝ)
    (h : ∑ T ∈ powersetCard S.card univ, F T ≤ (Fintype.card U).choose S.card * p) :
    (∑ e : Perm U, F (S.image e)) ≤ Fintype.card (Perm U) * p := by
  let D := powersetCard S.card (univ : Finset U)
  have he : D.card = (Fintype.card U).choose S.card := by
    unfold D
    rw [card_powersetCard, card_univ]
  have hp : (0:ℝ) < D.card := by
    rw [he]
    exact Nat.cast_pos.mpr (Nat.choose_pos (card_le_univ _))
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ T ∈ D, ∑ e : Perm U, F (T.image e) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun T hT ↦ (perm_sum_eq (mem_powersetCard.mp hT).2.symm F).symm
    _ ≤ _ := by
      rw [sum_comm]
      unfold D
      simp only [perm_sum, sum_const, nsmul_eq_mul, card_univ, card_powersetCard]
      exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card (Perm U)))).trans_eq
        (by ring)

theorem simultaneous_images (S : I → Finset U) (F : I → Finset U → ℝ) (p : I → ℝ)
    (h : ∀ i, ∑ T ∈ powersetCard (S i).card univ, F i T ≤
      (Fintype.card U).choose (S i).card * p i)
    (hs : ∑ i, p i < 1) : ∃ e : Perm U, ∑ i, F i ((S i).image e) < 1 := by
  by_contra! hbad
  have he := sum_le_sum (s := univ) (fun e _ ↦ hbad e)
  rw [sum_comm, sum_const, nsmul_eq_mul, card_univ] at he
  have hp : (0:ℝ) < Fintype.card (Perm U) := by positivity
  have hh := he.trans (sum_le_sum fun i _ ↦ perm_bound (S i) (F i) (p i) (h i))
  rw [← mul_sum, mul_le_mul_iff_right₀ hp] at hh
  exact hs.not_ge hh

end LinearArboricity.Cut
