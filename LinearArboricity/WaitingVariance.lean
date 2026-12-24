import LinearArboricity.WaitingJoint

/-! Accumulating the family tests down a dyadic branch. The initial
discrepancy is kept separate until the last estimate. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.TagTest
open Waiting

variable {V : Type*} [Fintype V] {b W k t w : ℝ} {a f p : V → ℝ}

inductive Halves (b W : ℝ) (a : V → ℝ) : ℝ → (V → ℝ) → Prop where
  | start {k : ℝ} (hk : 0 < k) : Halves b W a k a
  | step {k : ℝ} {p q : V → ℝ} (h : Halves b W a k p)
      (test : ∑ v, (q v - p v)^2 ≤ 2*b*W*k^(-(3 : ℝ)/4)) :
      Halves b W a (k/2) q

lemma Halves.pos (h : Halves b W a k p) : 0 < k := by
  induction h with
  | start hk => exact hk
  | step _ _ ih => exact half_pos ih

lemma growth_half (hk : 0 < k) :
    3/2 * k^(-(3 : ℝ)/4) ≤ (k/2)^(-(3 : ℝ)/4) := by
  have hh : (3 : ℝ)/2 ≤ (2 : ℝ) ^ ((3 : ℝ)/4) := by
    have hu := Real.rpow_le_rpow (by norm_num)
      (show ((3 : ℝ)/2)^4 ≤ (2 : ℝ)^3 by norm_num) (show (0 : ℝ) ≤ 1/4 by norm_num)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3/2),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((4 : ℕ) : ℝ)*(1/4) = 1 by norm_num, Real.rpow_one,
      show ((3 : ℕ) : ℝ)*(1/4) = 3/4 by norm_num] at hu
    exact hu
  rw [Real.div_rpow hk.le (by norm_num), neg_div,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

lemma Halves.accumulate (h : Halves b W a k p) (hb : 0 ≤ b) (hw : 0 ≤ W) :
    ∑ v, (p v - a v)^2 ≤ 40*b*W*k^(-(3 : ℝ)/4) := by
  induction h with
  | start hk =>
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero]
    positivity
  | @step k p q h test ih =>
    have hh (v) : (q v - a v)^2 ≤
        5/4*(p v - a v)^2 + 5*(q v - p v)^2 := by
      linarith only [sq_nonneg ((p v - a v) - 4*(q v - p v))]
    have hu := sum_le_sum (s := univ) (fun v _ => hh v)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hu
    linarith only [hu, ih, test, mul_le_mul_of_nonneg_left (growth_half h.pos)
      (mul_nonneg hb hw)]

lemma Halves.transfer (h : Halves b W a k p) (hb : 0 ≤ b) (hw : 0 ≤ W)
    (hi : ∑ v, (a v - f v)^2 ≤ t * W) :
    ∑ v, (p v - f v)^2 ≤ (80*b*k^(-(3 : ℝ)/4) + 2*t)*W := by
  have hh (v) : (p v - f v)^2 ≤ 2*(p v - a v)^2 + 2*(a v - f v)^2 := by
    linarith only [sq_nonneg ((p v - a v) - (a v - f v))]
  have hu := sum_le_sum (s := univ) (fun v _ => hh v)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hu
  linarith only [hu, h.accumulate hb hw, hi]

lemma variance_budget (hw : 1 < w) (hk : log w / 2 ≤ k) (hb : 0 ≤ b)
    (hb' : 320*b ≤ log w ^ ((1 : ℝ)/4)) (ht : 4*t ≤ iota w ^ 2) :
    80*b*k^(-(3 : ℝ)/4) + 2*t ≤ iota w ^ 2 := by
  have hp := Real.log_pos hw
  have hp' := (half_pos hp).trans_le hk
  have he : k^(-(3 : ℝ)/4) ≤ 2 * log w ^ (-(3 : ℝ)/4) := by
    have hh := Real.rpow_le_rpow hp.le
      (show log w ≤ k*2 by linarith only [hk]) (show (0 : ℝ) ≤ 3/4 by norm_num)
    rw [Real.mul_rpow hp'.le (by norm_num)] at hh
    have ht' : (2 : ℝ) ^ ((3 : ℝ)/4) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (3 : ℝ)/4 ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
    rw [neg_div, Real.rpow_neg hp'.le, Real.rpow_neg hp.le,
      ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hh, mul_le_mul_of_nonneg_left ht'
      (Real.rpow_nonneg hp'.le ((3 : ℝ)/4))]
  have heq : iota w ^ 2 =
      (log w ^ ((1 : ℝ)/4)) * (log w ^ (-(3 : ℝ)/4)) := by
    rw [iota, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    norm_num
  have hu := mul_le_mul_of_nonneg_right hb'
    (Real.rpow_nonneg hp.le (-(3 : ℝ)/4))
  rw [← heq] at hu
  linarith only [hu, ht, mul_le_mul_of_nonneg_left he hb]

end LinearArboricity.TagTest
