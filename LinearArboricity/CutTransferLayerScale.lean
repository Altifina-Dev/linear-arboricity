import LinearArboricity.CutTestLayers

/-! Scale comparisons for the directed layers in §11. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} [Fintype U] {E : U → U → Prop} {ζ t α : ℝ}

noncomputable def target (ζ : ℝ) : ℝ := ζ ^ (-(1:ℝ)/3)

theorem target_range (h : 16 ≤ ζ) : 1/ζ ≤ target ζ ∧ target ζ ≤ 1 := by
  have h₁ : 1 ≤ ζ := by linarith
  unfold target
  constructor
  · rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
  · exact Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num)

theorem layer_small (h : 16 ≤ ζ) :
    12 * (4 * (1/ζ^4)) + (2/(ζ^50)^5 + 20/ζ^12) ≤ target ζ / 16 := by
  have h₁ : 1 ≤ ζ := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hh : 1120 ≤ ζ^3 :=
    (by norm_num : (1120:ℝ) ≤ 16^3).trans (pow_le_pow_left₀ (by norm_num) h _)
  have he : 70/ζ^4 ≤ (1/ζ)/16 := by
    field_simp
    linarith only [hh]
  refine le_trans ?_ (he.trans (div_le_div_of_nonneg_right (target_range h).1 (by norm_num)))
  have hl (m : ℕ) (hm : 4 ≤ m) := one_div_le_one_div_of_le (pow_pos hp _)
    (pow_le_pow_right₀ h₁ hm)
  rw [← pow_mul, ← mul_one_div 2, ← mul_one_div 20, ← mul_one_div 70]
  linarith only [hl 12 (by decide), hl (50*5) (by decide)]

theorem layer_size (h : 16 ≤ ζ) (ht : ζ^6000 ≤ t) (ha : 0 < α) (hl : 1/α ≤ ζ^50) :
    16 * ζ^50 ≤ α^2 * (1/ζ^4)^2 * t := by
  have h₁ : 1 ≤ ζ := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hx : 1/ζ^50 ≤ α := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ ha).mp hl
  have he : 16 * ζ^158 ≤ t := by
    refine le_trans (mul_le_mul_of_nonneg_right h (pow_nonneg hp.le _)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h₁ (by decide : 158+1 ≤ 6000)).trans ht
  have ht' := (pow_pos hp _).trans_le ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx 2) (sq_nonneg _)) ht'.le)
  field_simp
  exact he

structure ArcHypotheses (E : U → U → Prop) (ζ t : ℝ) : Prop where
  large : 16 ≤ ζ
  order : log (Fintype.card U) ≤ ζ
  size : ζ^6000 ≤ t
  indeg : Incoming E univ t (1/ζ^4)
  outdeg : Incoming (fun v u ↦ E u v) univ t (1/ζ^4)
  cuts : Expands (arcs E) (unitSide U) (unitSide U) (target ζ * t)

namespace ArcHypotheses

variable (h : ArcHypotheses E ζ t)
include h

theorem one : 1 ≤ ζ := by linarith only [h.large]

theorem pos : 0 < ζ := zero_lt_one.trans_le h.one

theorem card : (Fintype.card U : ℝ) ≤ exp ζ := by
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (Fintype.card U)) with he | he
  · exact he.symm.le.trans (exp_pos _).le
  · exact (Real.log_le_iff_le_exp he).mp h.order

theorem few : 4 * (Fintype.card U : ℝ) < exp (ζ^50) := by
  have ha : 4 < exp ζ := by linarith only [h.large, Real.add_one_le_exp ζ]
  have hs : ζ + ζ ≤ ζ^50 := by
    refine le_trans ?_ (pow_le_pow_right₀ h.one (by decide : 2 ≤ 50))
    nlinarith only [h.large]
  exact ((mul_le_mul_of_nonneg_left h.card (by norm_num : (0:ℝ) ≤ 4)).trans_lt
    (mul_lt_mul_of_pos_right ha (exp_pos _))).trans_le
    (by rw [← exp_add]; exact exp_le_exp.mpr hs)

theorem start : Directed E (target ζ) (1/ζ^4) (ζ^50) t := by
  have hp := h.pos
  have he := le_self_pow₀ h.one (by decide : 50 ≠ 0)
  refine ⟨by linarith only [he, h.large], ?_, h.card.trans (exp_le_exp.mpr he),
    by positivity, ?_, (one_div_pos.mpr hp).trans_le (target_range h.large).1,
    (target_range h.large).2, h.indeg, h.outdeg, h.cuts⟩
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ h.one (by decide : 50*100 ≤ 6000)).trans h.size
  · linarith only [layer_small h.large, one_div_pos.mpr (pow_pos hp 4),
      show 0 < 20/ζ^12 by positivity]

end ArcHypotheses
end LinearArboricity.Cut
