import LinearArboricity.CutTransferReturn
import LinearArboricity.CutTestReturnCost

/-! A return layer whose cost is below one satisfies both required controls. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} [Fintype U] {E : U → U → Prop} {A : Finset U} {r t α β ε : ℝ} {n : ℕ}

private theorem degree_estimate {d x : ℝ} (ht : 0 < t) (ha : 0 < α) (he : 0 ≤ ε)
    (he' : 3*ε ≤ 1) (hl : α ≤ β) (hu : β ≤ (1+ε)*α)
    (hd : t * (1-2*ε) ≤ d) (hd' : d ≤ t * (1+ε)) (hx : |x - d * β| < β * ε * t) :
    α*t * (1-4*ε) ≤ x ∧ x ≤ α*t * (1+4*ε) := by
  obtain ⟨hl', hu'⟩ := abs_lt.mp hx
  have hb := ha.trans_le hl
  constructor
  · have hh := mul_le_mul_of_nonneg_right hl (mul_nonneg ht.le
      (show 0 ≤ 1 - 3*ε by linarith only [he']))
    linarith only [hl', mul_le_mul_of_nonneg_right hd hb.le, hh,
      mul_nonneg (mul_nonneg ha.le ht.le) he]
  · have hh := mul_le_mul_of_nonneg_right hu (mul_nonneg ht.le
      (show 0 ≤ 1 + 2*ε by positivity))
    have hh' : (1+ε)*(1+2*ε) ≤ 1+4*ε := by
      nlinarith only [he, he']
    linarith only [hu', mul_le_mul_of_nonneg_right hd' hb.le, hh,
      mul_le_mul_of_nonneg_left hh' (mul_nonneg ha.le ht.le)]

theorem Incoming.return_good (hd : Incoming E univ t ε) (w : Bounds (normArcs E t) r t)
    (he : 0 ≤ ε) (he' : 3*ε ≤ 1) (ha : 0 < α) (hb' : β ≤ 1) (hl : 1/α ≤ r)
    (h₁ : α ≤ β) (h₂ : β ≤ (1+ε)*α) (T : Finset A) (hm : α * Fintype.card U = T.card)
    (hx : ∀ v, ((Aᶜ.filter fun u ↦ E u v).card : ℝ) ≤ ε * t)
    (hf : returnCost E A r t ε α β T < 1) :
    ReturnSide E r t ε ha (T.image Subtype.val) := by
  have ht := w.time
  have hb := ha.trans_le h₁
  unfold returnCost at hf
  split at hf
  case isFalse =>
    exact False.elim (not_lt.mpr
      (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ deviation_nonneg _ _ _ _ _)) hf)
  rename_i htest
  rw [zero_add] at hf
  refine ⟨by rw [card_image_of_injective _ Subtype.val_injective, hm], ?_, ?_⟩
  · intro v
    rw [eligible_image]
    have hh := lt_of_le_of_lt (single_le_sum
      (f := fun v ↦ deviation (eligible E A v) β ε t (bits T))
      (fun _ _ ↦ deviation_nonneg _ _ _ _ _) (mem_univ v)) hf
    change deviation (eligible E A v) β ε t (bits T) < 1 at hh
    unfold deviation at hh
    split at hh
    · exact False.elim (lt_irrefl _ hh)
    rename_i hv
    refine degree_estimate ht ha he he' h₁ h₂ ?_ ?_ (not_le.mp hv)
    · linarith only [(hd v).1, eligible_count E A v, hx v]
    · linarith only [(hd v).2, eligible_count E A v,
        Nat.cast_nonneg (α := ℝ) (Aᶜ.filter fun u ↦ E u v).card]
  · have hs (v) : ∑ u, normArcs E t u v ≤ 2 := by
      rw [norm_sum, div_le_iff₀ ht]
      refine (hd v).2.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [he']) ht.le
    have hcut (v) : ∑ u ∈ Aᶜ, normArcs E t u v ≤ ε := by
      rw [norm_sum, div_le_iff₀ ht]
      exact hx v
    intro Y _ R hr
    exact excluded_change w hs he ha hb ((le_div_iff₀ ha).mpr (by simpa using h₁))
      ((div_le_iff₀ ha).mpr h₂) hl hb' hcut hr T htest

end LinearArboricity.Cut
