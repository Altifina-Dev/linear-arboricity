import LinearArboricity.CutTransferPayments

/-!
Numerical comparisons for the ranks used in §11.2.1. In particular
the loss from ineligible edges and mates contributes less than the
error allowed in the expected weighted degree of an end.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open LinearArboricity.Scale Body

variable {d k : ℕ} {q : ℝ}

noncomputable def height (d : ℕ) := L4 d ^ ((1:ℝ)/200)
noncomputable def meanDegree (d k : ℕ) := 4 * (1 - tau d)^2 * k / L2 d^24

structure StageSize (d k : ℕ) (q : ℝ) : Prop where
  large : Pool.Large d
  many : Stage.minimum d ≤ k
  small : k ≤ d
  low : (k : ℝ) ≤ q
  high : q ≤ 4*k

namespace StageSize

variable (s : StageSize d k q)
include s

lemma minimum : L4 d ^ 10 ≤ (k : ℝ) := (Stage.minimum_bound d).trans (Nat.cast_le.mpr s.many)

lemma positive : 0 < (k : ℝ) := (pow_pos s.large.pos _).trans_le s.minimum

lemma one : 1 ≤ height d := Real.one_le_rpow s.large.one (by norm_num)

lemma pos : 0 < height d := zero_lt_one.trans_le s.one

lemma height_power : height d ^ 200 = L4 d := by
  rw [height,← Real.rpow_mul_natCast s.large.pos.le,
    show (1:ℝ)/200 * (200:ℕ) = 1 by norm_num,Real.rpow_one]

lemma hundred : height d ^ 100 = √(L4 d) := by
  rw [height,← Real.rpow_mul_natCast s.large.pos.le,Real.sqrt_eq_rpow]
  norm_num

lemma high_enough : L3 d ^ 25 ≤ height d := by
  apply le_of_pow_le_pow_left₀ (by decide : 200 ≠ 0) s.pos.le
  rw [s.height_power,← pow_mul]
  exact s.large.sizes.three_le

lemma two : L2 d ^ 24 ≤ height d := by
  apply le_of_pow_le_pow_left₀ (by decide : 200 ≠ 0) s.pos.le
  rw [s.height_power,← pow_mul]
  exact (pow_le_pow_right₀ s.large.regular.one (by decide : 24 * 200 ≤ 5000)).trans
    s.large.separate

lemma half : tau d ≤ 1/2 := by
  have hh : 2 ≤ L3 d := (s.large.growth.one _).trans (Nat.le_ceil _)
  have he := hh.trans (le_self_pow₀ (by linarith : 1 ≤ L3 d) (by decide : 8 ≠ 0))
  exact one_div_le_one_div_of_le (by norm_num) he

lemma slack : 40 * L2 d ^ 24 * height d ^ 9 ≤ √(L4 d) := by
  have hh : 40 ≤ L2 d ^ 24 := by
    refine le_trans ?_ (pow_le_pow_right₀ s.large.regular.one (by decide : 2 ≤ 24))
    nlinarith only [s.large.regular.scale]
  rw [← s.hundred]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (hh.trans s.two) s.two
      (by positivity) s.pos.le) (pow_nonneg s.pos.le _)) ?_
  rw [← sq,← pow_add]
  exact pow_le_pow_right₀ s.one (by decide)

lemma lower_mean : (k : ℝ) / L2 d ^ 24 ≤ meanDegree d k := by
  refine div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_) (by positivity)
  have hh : (1:ℝ)/2 ≤ 1 - tau d := by linarith only [s.half]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hh 2]

lemma mean_pos : 0 < meanDegree d k := (div_pos s.positive (pow_pos s.large.regular.pos _)).trans_le
  s.lower_mean

lemma lower : height d ^ 50 ≤ meanDegree d k := by
  refine le_trans ?_ s.lower_mean
  rw [le_div_iff₀ (pow_pos s.large.regular.pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left s.two (pow_nonneg s.pos.le _)) ?_
  rw [← pow_succ]
  exact (pow_le_pow_right₀ s.one (by decide : 51 ≤ 200)).trans
    (s.height_power.le.trans (Payment.minimum_four s.large s.many))

lemma loss_scale :
    L2 d ^ 12 * (2 * (L4 d + 2 * √(L4 d)) + 1) ≤ 7 * ((k:ℝ) / √(L4 d)) := by
  have hp := s.large.pos
  have hh : √(L4 d) ≤ L4 d := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_self_of_one_le s.large.one (by norm_num)
  have ht := (pow_le_pow_right₀ s.large.regular.one (by decide : 12 ≤ 5000)).trans s.large.separate
  have he : L4 d ^ 2 ≤ k / √(L4 d) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hp)]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
      ((pow_succ (L4 d) 2).ge.trans ((pow_le_pow_right₀ s.large.one (by decide : 3 ≤ 10)).trans
        s.minimum))
  exact (mul_le_mul ht (by linarith only [hh,s.large.one] :
    2 * (L4 d + 2 * √(L4 d)) + 1 ≤ 7 * L4 d) (by positivity) hp.le).trans (by linarith only [he])

lemma total_scale :
    L2 d ^ 12 * (2 * (L4 d + 2 * √(L4 d)) + 1) +
        4 * L4 d ^ (-(2:ℝ)/3) * q + 2 * (2 * L4 d ^ (-(3:ℝ)/4) * q) ≤
      40 * ((k:ℝ) / √(L4 d)) := by
  have hp := s.large.pos
  have ht : 0 < q := s.positive.trans_le s.low
  have hh (r : ℝ) (hr : r ≤ -(1:ℝ)/2) :
      L4 d ^ r * q ≤ 4 * ((k:ℝ) / √(L4 d)) := by
    refine le_trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le s.large.one hr)
      s.high ht.le (Real.rpow_nonneg hp.le _)) ?_
    rw [neg_div,Real.rpow_neg hp.le,← Real.sqrt_eq_rpow]
    exact le_of_eq (by ring)
  linarith only [s.loss_scale,hh (-(2:ℝ)/3) (by norm_num),hh (-(3:ℝ)/4) (by norm_num),
    div_nonneg s.positive.le (Real.sqrt_nonneg (L4 d))]

lemma deviation : 40 * ((k:ℝ) / √(L4 d)) ≤ meanDegree d k / height d ^ 9 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right s.lower_mean (pow_nonneg s.pos.le _))
  have hp := s.large.regular.pos
  have hh := s.pos
  have ht := Real.sqrt_pos.mpr s.large.pos
  field_simp
  first | exact s.slack | linarith only [mul_le_mul_of_nonneg_right s.slack (Nat.cast_nonneg (α := ℝ) k)]

end StageSize
end LinearArboricity.Cycles.StageRanks
