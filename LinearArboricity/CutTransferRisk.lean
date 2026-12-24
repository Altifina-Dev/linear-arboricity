import LinearArboricity.CutTransferRange

/-!
Numerical budget in the local lemma for marking. The scope of each test
can have size n₀⁶. Loads of other tests are added directly, allowing a
separate bound for the exit tests.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open LinearArboricity.Scale Body Cut.Draw

variable {d k : ℕ} {q : ℝ}

noncomputable def width (d : ℕ) := (n0 d:ℝ)^6

namespace StageSize

variable (s : StageSize d k q)
include s

lemma three : 2 ≤ L3 d := (s.large.growth.one _).trans (Nat.le_ceil _)

lemma height_big : 320 ≤ height d := by
  refine le_trans (b := L3 d^9) ?_ ?_
  · exact (by norm_num : (320:ℝ) ≤ 2^9).trans (pow_le_pow_left₀ (by norm_num) s.three _)
  · exact (pow_le_pow_right₀ (by linarith only [s.three] : 1 ≤ L3 d) (by decide : 9 ≤ 25)).trans
      s.high_enough

lemma demand_tail : L3 d^9 ≤ (meanDegree d k / height d ^ 8 / 2)^2 / (4 * (20 * k)) := by
  have hh : L3 d ^ 9 ≤ height d :=
    (pow_le_pow_right₀ (by linarith only [s.three] : 1 ≤ L3 d) (by decide : 9 ≤ 25)).trans
      s.high_enough
  have h₀ : (k : ℝ) / height d ≤ meanDegree d k :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos s.large.regular.pos _)
      s.two).trans s.lower_mean
  have hk := s.positive
  have hp := s.pos
  have ht : 320 * height d ^ 19 ≤ (k : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right s.height_big (by positivity)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ s.one (by decide : 20 ≤ 200)).trans
      (s.height_power.le.trans (Payment.minimum_four s.large s.many))
  refine hh.trans (le_trans ?_ (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (by positivity) (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h₀
      (pow_nonneg hp.le 8)) (by norm_num : (0:ℝ) ≤ 2)) 2) (by positivity)))
  field_simp
  linarith only [ht]

lemma together_bound : L3 d ^ 9 ≤ tau d ^ 4 * (k:ℝ) := by
  have hp : 0 < L3 d := by linarith only [s.three]
  rw [tau,div_pow,one_pow,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_add]
  exact (pow_le_pow_right₀ (by linarith only [s.three] : 1 ≤ L3 d)
    (by decide : 9 + 8 * 4 ≤ 5000)).trans
    (s.large.sizes.three_le.trans (Payment.minimum_four s.large s.many))

lemma test_small : togetherCost d < 1 := by
  rw [togetherCost,exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
  have he := (by norm_num : (6:ℝ) ≤ 2^9).trans (pow_le_pow_left₀ (by norm_num) s.three _)
  linarith only [he,Real.add_one_le_exp (L3 d^9)]

lemma fee_bound : fee (height d) (meanDegree d k) (20*k) ≤ togetherCost d :=
  mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (neg_le_neg s.demand_tail))
    (Real.exp_pos _).le (by norm_num)

lemma test_width : 3 * (20 * (k:ℝ)) ≤ width d := by
  have hn := s.large.bounds.large
  have hs : (60:ℝ) ≤ (n0 d:ℝ)^5 := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ (n0 d:ℝ)) (by decide : 2 ≤ 5))
    nlinarith only [hn]
  have hk := (Nat.cast_le (α := ℝ)).mpr (s.small.trans s.large.dom)
  rw [← mul_assoc,width,show 6=5+1 by rfl,pow_succ]
  exact mul_le_mul (by linarith only [hs]) hk (Nat.cast_nonneg _) (by positivity)

lemma group_risk : width d * (3*(20*k)*fee (height d) (meanDegree d k) (20*k) +
    width d*togetherCost d) ≤ 1/2 := by
  have hn := s.large.bounds.large
  have hc : 24 * width d ^ 2 ≤ (n0 d:ℝ)^13 := by
    rw [width,← pow_mul,show 13 = 6 * 2 + 1 by rfl,pow_succ,mul_comm (24:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hn]) (by positivity)
  have he : (n0 d:ℝ)^13 ≤ exp (L3 d ^ 9) := by
    have hl := s.large.regular.dpos.trans_le (Nat.cast_le.mpr s.large.dom)
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    norm_num
    have hh := (pow_le_pow_right₀ s.large.regular.one
      (by decide : 2004 ≤ 5000)).trans s.large.sizes.two_le
    have ht := le_self_pow₀ (by linarith only [s.three] : 1 ≤ L3 d) (by decide : 9 ≠ 0)
    linarith only [s.large.times,s.large.bounds.log,hh,ht]
  have ht : 0 ≤ fee (height d) (meanDegree d k) (20*k) := by unfold fee; positivity
  have hw : 0 ≤ width d := by unfold width; positivity
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul s.test_width s.fee_bound ht hw) le_rfl) hw) ?_
  rw [togetherCost,exp_neg,← div_eq_mul_inv]
  have hp := Real.exp_pos (L3 d ^ 9)
  field_simp
  linarith only [hc,he]

end StageSize
end LinearArboricity.Cycles.StageRanks
