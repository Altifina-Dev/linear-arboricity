import LinearArboricity.CutTransferExclude
import LinearArboricity.CutTestDegrees

/-! Estimates for a uniform layer drawn from the vertices outside the connections. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} [Fintype U] {E : U → U → Prop} {A : Finset U} {r t α β ε : ℝ} {n : ℕ}

noncomputable def eligible (E : U → U → Prop) (A : Finset U) (v : U) : Finset A :=
  univ.filter fun a ↦ E a v

noncomputable def returnCost (E : U → U → Prop) (A : Finset U) (r t ε α β : ℝ) (T : Finset A) :=
  (if Tests (fun a : A ↦ normArcs E t a) r t (layerRange U t)
    (fun a ↦ β/α * gain β (bits T a)) then 0 else 1 : ℝ) +
    ∑ v, deviation (eligible E A v) β ε t (bits T)

theorem returnCost_nonneg (E : U → U → Prop) (A : Finset U) (r t ε α β : ℝ) (T : Finset A) :
    0 ≤ returnCost E A r t ε α β T :=
  add_nonneg (by split <;> norm_num) (sum_nonneg fun _ _ ↦ deviation_nonneg _ _ _ _ _)

omit [Fintype U] in
theorem eligible_image (E : U → U → Prop) (A : Finset U) (T : Finset A) (v : U) :
    ((T.image Subtype.val).filter fun u ↦ E u v).card =
      ((eligible E A v).filter fun u ↦ bits T u).card := by
  rw [filter_image, card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext u
  simp [eligible, bits, and_comm]

theorem eligible_count (E : U → U → Prop) (A : Finset U) (v : U) :
    ((eligible E A v).card : ℝ) + (Aᶜ.filter fun u ↦ E u v).card =
      ((univ.filter fun u ↦ E u v).card : ℝ) := by
  have he : (eligible E A v).card = (A.filter fun u ↦ E u v).card := by
    have hh := eligible_image E A univ v
    rw [show (univ : Finset A).image Subtype.val = A by ext; simp] at hh
    simpa [bits] using hh.symm
  have hd : Disjoint (A.filter fun u ↦ E u v) (Aᶜ.filter fun u ↦ E u v) :=
    (disjoint_compl_right (a := A)).mono (filter_subset _ _) (filter_subset _ _)
  rw [he, ← Nat.cast_add, ← card_union_of_disjoint hd, ← filter_union, union_compl]

theorem Incoming.return_bound (hd : Incoming E univ t ε) (w : Bounds (normArcs E t) r t)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (ha : 0 < α) (hb : 0 < β) (hb' : β ≤ 1)
    (hl : 1/α ≤ r) (ht : 16*r ≤ β^2 * ε^2 * t)
    (hm : β * A.card = n) (hn : n ≤ A.card) :
    (∑ T ∈ powersetCard n univ, returnCost E A r t ε α β T) ≤
      A.card.choose n * (2 * exp (-r)) := by
  have hw := w.restrict (⟨Subtype.val, Subtype.val_injective⟩ : A ↪ U)
  have hc := hw.fixed_size (by rw [Fintype.card_coe]
                               exact (Nat.cast_le.mpr (card_le_univ A)).trans w.columns)
    hb hb' (div_pos hb ha) (by rw [div_right_comm, div_self hb.ne']; exact hl)
    (by simpa using hm) (by simpa using hn) (layerRange U t)
  rw [Fintype.card_coe] at hc
  have hh (v : U) : ((eligible E A v).card : ℝ) ≤ 2*t := by
    have hu := eligible_count E A v
    refine le_trans ?_ ((hd v).2.trans ?_)
    · linarith only [hu, Nat.cast_nonneg (α := ℝ) (Aᶜ.filter fun u ↦ E u v).card]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [he']) w.time.le
  unfold returnCost
  rw [sum_add_distrib, two_mul, mul_add]
  refine add_le_add hc ?_
  rw [sum_comm]
  have hu : (Fintype.card A : ℝ) ≤ exp r := by
    rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr (card_le_univ A)).trans w.columns
  refine le_trans (sum_le_sum (fun v _ ↦ deviation_fixed hb hb' he ht (hh v)
    w.large hu (by simpa using hm) (by simpa using hn))) ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right w.columns (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [w.large]

end LinearArboricity.Cut
