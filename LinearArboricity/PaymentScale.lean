import LinearArboricity.PaymentPairs

/-! Scale comparisons. Large powers of the three scales follow
directly from the growth assumptions already used for the pools. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ}

lemma small_power {a b : ℕ} (h : Pool.Large d) (ha : a + b ≤ 5000) :
    L2 d ^ a * L3 d ^ b ≤ L4 d := by
  have ht : L2 d ≤ L3 d :=
    (by simpa using pow_le_pow_right₀ h.regular.one (by decide : 1 ≤ 5000) : L2 d ≤ L2 d^5000).trans
      h.sizes.two_le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.regular.pos.le ht a)
    (pow_nonneg (h.regular.pos.le.trans ht) b)).trans ?_
  rw [← pow_add]
  exact (pow_le_pow_right₀ (h.regular.one.trans ht) ha).trans h.sizes.three_le

lemma power_two {a : ℕ} (h : Pool.Large d) (ha : a ≤ 5000) :
    L2 d ^ a ≤ L3 d := (pow_le_pow_right₀ h.regular.one ha).trans h.sizes.two_le

lemma three_lower (h : Pool.Large d) : L2 d ≤ L3 d := by
  simpa using power_two h (by decide : 1 ≤ 5000)

lemma power_four {a : ℕ} (h : Pool.Large d) (ha : a ≤ 5000) :
    L4 d ^ a ≤ d := (pow_le_pow_right₀ h.one ha).trans h.sizes.four_le

lemma power_three {a : ℕ} (h : Pool.Large d) (ha : a ≤ 5000) :
    L3 d ^ a ≤ L4 d :=
  (pow_le_pow_right₀ (h.regular.one.trans (three_lower h)) ha).trans h.sizes.three_le

lemma four_le (h : Pool.Large d) : L4 d ≤ d := by
  simpa using power_four h (by decide : 1 ≤ 5000)

lemma four_lower (h : Pool.Large d) : L2 d ≤ L4 d :=
  (three_lower h).trans (by simpa using power_three h (by decide : 1 ≤ 5000))

lemma constant (h : Pool.Large d) : 4096 ≤ L2 d ^ 3 := by
  exact le_trans (by norm_num : (4096:ℝ) ≤ 16^3) (pow_le_pow_left₀ (by norm_num) h.regular.scale 3)

lemma small_constant (h : Pool.Large d) : 4096 ≤ L4 d :=
  (constant h).trans ((pow_le_pow_right₀ h.regular.one (by decide : 3 ≤ 5000)).trans h.separate)

lemma minimum (_h : Pool.Large d) (hk : Stage.minimum d ≤ k) :
    L4 d ^ 10 ≤ k := (Stage.minimum_bound d).trans (Nat.cast_le.mpr hk)

lemma minimum_four (h : Pool.Large d) (hk : Stage.minimum d ≤ k) : L4 d ≤ k :=
  (by simpa using pow_le_pow_right₀ h.one (by decide : 1 ≤ 10) : L4 d ≤ L4 d^10).trans
    (minimum h hk)

lemma fourth_root (h : Pool.Large d) : L2 d ^ 15 ≤ L4 d ^ ((1 : ℝ)/4) := by
  have hh : L2 d ^ 60 ≤ L4 d :=
    (pow_le_pow_right₀ h.regular.one (by decide : 60 ≤ 5000)).trans h.separate
  have hh' := Real.rpow_le_rpow (pow_nonneg h.regular.pos.le _) hh (show 0 ≤ (1 : ℝ)/4 by norm_num)
  rw [← Real.rpow_natCast_mul h.regular.pos.le, show ((60 : ℕ) : ℝ)*(1/4) = (15 : ℕ) by norm_num,
    Real.rpow_natCast] at hh'
  exact hh'

lemma small_scalar (h : Pool.Large d) : L4 d ^ (-(3 : ℝ)/4) * L2 d ^ 12 ≤ 1 / 100 := by
  have hh : 100 * L2 d ^ 12 ≤ L4 d ^ ((3:ℝ)/4) := by
    refine le_trans ?_ ((fourth_root h).trans (Real.rpow_le_rpow_of_exponent_le h.one
      (by norm_num : (1:ℝ)/4 ≤ 3/4)))
    rw [show (15:ℕ) = 3+12 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [constant h]) (pow_nonneg h.regular.pos.le _)
  rw [neg_div, Real.rpow_neg h.pos.le, inv_mul_eq_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos h.pos _) (by norm_num)]
  linarith only [hh]

lemma small_pool (h : Pool.Large d) : (1:ℝ) / L4 d * L2 d ^ 12 ≤ 1 / 100 := by
  refine le_trans ?_ (small_scalar h)
  rw [one_div, ← Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h.one (by norm_num))
    (pow_nonneg h.regular.pos.le _)

end LinearArboricity.Payment
