import LinearArboricity.CutTransferLayerClaim

/-! Scale comparisons for the return part of §11. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} [Fintype U] {ζ t : ℝ} {E : U → U → Prop} {A : Finset U}

theorem return_small (h : 16 ≤ ζ) :
    12 * (4 * (1/ζ^4)) + (2/(ζ^50)^5 + 6*(1/ζ^4)) ≤ target ζ / 16 := by
  have h₁ : 1 ≤ ζ := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hh : 1120 ≤ ζ^3 :=
    (by norm_num : (1120:ℝ) ≤ 16^3).trans (pow_le_pow_left₀ (by norm_num) h _)
  have he : 70/ζ^4 ≤ (1/ζ)/16 := by
    field_simp
    linarith only [hh]
  refine le_trans ?_ (he.trans (div_le_div_of_nonneg_right (target_range h).1 (by norm_num)))
  have hl := one_div_le_one_div_of_le (pow_pos hp _)
    (pow_le_pow_right₀ h₁ (by decide : 4 ≤ 50*5))
  rw [← pow_mul, ← mul_one_div 2, ← mul_one_div 70]
  linarith only [hl, one_div_pos.mpr (pow_pos hp 4)]

theorem exclusion_small (h : 16 ≤ ζ) :
    3*(1/ζ^4) ≤ 1 ∧ 2/ζ^12 ≤ (1/ζ^4)/2 ∧ 3/ζ^12 ≤ 1/ζ^4 := by
  have h₁ : 1 ≤ ζ := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hs : 4*ζ^4 ≤ ζ^12 := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ ζ)
      (pow_nonneg hp.le _)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h₁ (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_one_div, div_le_one (by positivity)]
    exact le_trans (by linarith : 3 ≤ ζ) (le_self_pow₀ h₁ (by decide))
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hs]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hs, pow_pos hp 4]

theorem ArcHypotheses.available [Nonempty U] (h : ArcHypotheses E ζ t)
    (hx : (Aᶜ.card : ℝ) ≤ (2/ζ^12) * Fintype.card U) :
    0 < (A.card : ℝ) ∧ (Fintype.card U : ℝ) ≤ (1+1/ζ^4) * A.card := by
  obtain ⟨hl, hh, _⟩ := exclusion_small h.large
  have hp := h.pos
  have hn : (0 : ℝ) < Fintype.card U := by positivity
  have he : (A.card : ℝ) + Aᶜ.card = Fintype.card U := by
    exact_mod_cast card_add_card_compl A
  have hu := hx.trans (mul_le_mul_of_nonneg_right hh hn.le)
  have ha : (Fintype.card U : ℝ)/2 ≤ A.card := by
    linarith only [hu, he, hn, mul_le_mul_of_nonneg_right hl hn.le]
  exact ⟨(by positivity : 0 < (Fintype.card U : ℝ)/2).trans_le ha,
    by linarith only [hu, he, mul_le_mul_of_nonneg_left ha (one_div_pos.mpr (pow_pos hp 4)).le]⟩

theorem ArcHypotheses.fractions [Nonempty U] (h : ArcHypotheses E ζ t)
    (hx : (Aᶜ.card : ℝ) ≤ (2/ζ^12) * Fintype.card U) (m : ℕ) :
    (m:ℝ) / Fintype.card U ≤ m / (A.card : ℝ) ∧
    (m:ℝ) / A.card ≤ (1+1/ζ^4)*(m / (Fintype.card U : ℝ)) := by
  obtain ⟨ha, he⟩ := h.available hx
  have hn : (0 : ℝ) < Fintype.card U := by positivity
  refine ⟨div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha (Nat.cast_le.mpr (card_le_univ A)), ?_⟩
  rw [← mul_div_assoc, div_le_div_iff₀ ha hn]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m)]

end LinearArboricity.Cut
