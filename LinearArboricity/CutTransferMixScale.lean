import LinearArboricity.CutTransferLayerScale

/-! Scale comparisons for the contraction and the length of the connections. -/

open Real
open scoped Classical

namespace LinearArboricity.Cut

noncomputable def rate (ζ : ℝ) := target ζ / 64

structure Mixing (ζ : ℝ) : Prop where
  large : 1000000 ≤ ζ

namespace Mixing

variable {ζ : ℝ} (h : Mixing ζ)
include h

theorem base : 16 ≤ ζ := by linarith only [h.large]

theorem pos : 0 < ζ := by linarith only [h.large]

theorem inv : 0 < 1/ζ ∧ 1/ζ ≤ 1/16 :=
  ⟨one_div_pos.mpr h.pos, one_div_le_one_div_of_le (by norm_num) h.base⟩

theorem ratio : 0 < rate ζ ∧ rate ζ ≤ 1 := by
  obtain ⟨ha,hb⟩ := target_range h.base
  unfold rate
  exact ⟨by linarith only [ha, h.inv.1], by linarith only [hb]⟩

theorem speed : 1/(4096*ζ) ≤ (rate ζ)^2 := by
  have he : 1/ζ ≤ (target ζ)^2 := by
    rw [one_div, ← Real.rpow_neg_one, target, ← Real.rpow_mul_natCast h.pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [h.base]) (by norm_num)
  rw [rate, div_pow, mul_comm 4096, ← div_div, show (64:ℝ)^2 = 4096 by norm_num]
  exact div_le_div_of_nonneg_right he (by norm_num)

theorem errors : 2*(1/ζ^4) ≤ 1/2 ∧ 2*(2*(1/ζ^4)) ≤ (rate ζ)^2/12 ∧
    2*(2*(1/ζ^4)) * (1+8*(1/ζ)) ≤ (rate ζ)^2/3*(1/ζ) := by
  have hp := h.pos
  have he : 2*(1/ζ^4) ≤ 1/2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h.base, le_self_pow₀ (by linarith only [h.base] : 1 ≤ ζ) (by decide : 4 ≠ 0)]
  have hs : 2*(2*(1/ζ^4)) ≤ (rate ζ)^2/12 * (1/ζ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h.speed (by norm_num : (0:ℝ) ≤ 12)) h.inv.1.le)
    field_simp
    nlinarith only [h.large]
  have hl := mul_le_mul_of_nonneg_left h.inv.2 (sq_nonneg (rate ζ))
  refine ⟨he, by linarith only [hs,hl,sq_nonneg (rate ζ)], ?_⟩
  linarith only [hs, mul_le_mul_of_nonneg_left h.inv.2 (show 0 ≤ 1/ζ^4 by positivity),
    show 0 ≤ 1/ζ^4 by positivity]

theorem short {k : ℕ} (hk : k+1 ≤ ⌈ζ^3⌉₊) :
    (k+1:ℝ) * (5/2 * (1/ζ^4)) ≤ 3*(1/ζ) := by
  have hp := h.pos
  have hh : (k+1:ℝ) ≤ ζ^3+1 := by
    exact (by exact_mod_cast hk : (k+1:ℝ) ≤ ⌈ζ^3⌉₊).trans (Nat.ceil_lt_add_one (by positivity)).le
  field_simp
  linarith only [hh, h.base, le_self_pow₀ (by linarith only [h.base] : 1 ≤ ζ)
    (by decide : 3 ≠ 0)]

theorem long {k n : ℕ} (hk : ζ^3/6 - 2 ≤ k) (hn : (n:ℝ) ≤ exp ζ) :
    4*n*exp (-(k*(rate ζ)^2/4)) ≤ 1/ζ := by
  have hp := h.pos
  have hh : ζ^3/8 ≤ k := by
    linarith only [hk, h.large, le_self_pow₀ (by linarith only [h.base] : 1 ≤ ζ)
      (by decide : 3 ≠ 0)]
  have he : 3 * ζ ≤ k*(rate ζ)^2/4 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul hh h.speed (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 4))
    field_simp
    linarith only [h.large]
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hp, one_mul]
  refine le_trans ?_ (exp_le_exp.mpr he)
  rw [show 3 * ζ = ζ + (ζ + ζ) by ring, exp_add, exp_add]
  have h₁ := Real.add_one_le_exp ζ
  linarith only [mul_le_mul_of_nonneg_right hn hp.le,
    mul_le_mul_of_nonneg_left (by nlinarith only [h₁, h.base] : 4*ζ ≤ exp ζ * exp ζ)
      (exp_pos ζ).le]

end Mixing
end LinearArboricity.Cut
