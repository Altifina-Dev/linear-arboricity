import LinearArboricity.WaitingScoreBudget

/-! A common scale d^(1/100) for the numerical budgets of the score,
retention and side tests. -/

open Real Finset
open scoped Classical

namespace LinearArboricity.Terminal.Scores
open Fragments TagTest Project Links Scale

variable {K d i : ℕ}

noncomputable def unit (d : ℕ) := (d:ℝ)^((1:ℝ)/100)

lemma unit_eq (d : ℕ) : unit d ^ 100 = (d:ℝ) := by
  rw [unit,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma degree_bound (h : Transfer.Large K d) (hi : i ≤ 1000) :
    L2 d ^ i ≤ unit d := by
  have hh : 1 ≤ L2 d := by linarith only [big h]
  have h3 : 1 ≤ L3 d := (one_le_pow₀ hh).trans h.growth.two_le
  have h4 : 1 ≤ L4 d := (one_le_pow₀ h3).trans h.growth.three_le
  have hr : 100000 ≤ Transfer.r0 := by decide
  have h1 : L3 d ≤ L4 d := le_trans
    (by simpa using pow_le_pow_right₀ h3 (show 1 ≤ K+Transfer.r0 by omega)) h.growth.three_le
  have h2 : L4 d ≤ d := le_trans
    (by simpa using pow_le_pow_right₀ h4 (show 1 ≤ K+Transfer.r0 by omega)) h.growth.four_le
  refine le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) (by unfold unit; positivity) ?_
  rw [unit_eq,← pow_mul]
  exact (pow_le_pow_right₀ hh (show i*100 ≤ K+Transfer.r0 by omega)).trans
    (h.growth.two_le.trans (h1.trans h2))

lemma unit_big (h : Transfer.Large K d) : 1000000000 ≤ unit d :=
  (big h).trans (by simpa using degree_bound h (by decide : 1 ≤ 1000))

lemma unit_one (h : Transfer.Large K d) : 1 ≤ unit d := by linarith only [unit_big h]

lemma unit_pos (h : Transfer.Large K d) : 0 < unit d := zero_lt_one.trans_le (unit_one h)

lemma unit_log (h : Transfer.Large K d) : (K+20:ℝ)*log d ≤ unit d := by
  have hu : L2 d ≤ unit d := by simpa using degree_bound h (by decide : 1 ≤ 1000)
  have he : (K+20:ℝ) ≤ 2*log d := by linarith only [h.control.2.1,h.log]
  refine (mul_le_mul_of_nonneg_right he h.pos.le).trans ?_
  have h2 := pow_le_pow_right₀ h.growth.log_degree.le (by decide : 2 ≤ 3)
  linarith only [h2,log_cube h,hu,sq_nonneg (log d)]

lemma unit_gap (h : Transfer.Large K d) (i j : ℕ) (hij : i < j) :
    1000000000 * unit d ^ i ≤ unit d ^ j := by
  refine le_trans ?_ (pow_le_pow_right₀ (unit_one h) hij)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (unit_big h) (pow_nonneg (unit_pos h).le _)

lemma expense (h : Transfer.Large K d) :
    Cost ((d:ℝ)^K) (exp (unit d ^ 2)) (unit d ^ 20) (allowance d/8) (allowance d) := by
  have hp := h.cover.pos
  have hb : (d:ℝ)^K = exp ((K:ℝ)*log d) := by rw [Real.exp_nat_mul,Real.exp_log hp]
  refine ⟨(exp_pos _).le,by unfold allowance; positivity,by unfold allowance; positivity,?_⟩
  rw [hb,← exp_add,← exp_add,allowance,← Real.le_log_iff_exp_le
    (by positivity),log_div (by positivity) (by norm_num),log_div (by norm_num)
    (by positivity),log_one,log_pow]
  push_cast
  have hu := pow_le_pow_right₀ (unit_one h) (by decide : 1 ≤ 2)
  rw [pow_one] at hu
  linarith only [unit_log h,hu,unit_gap h 2 20 (by decide),unit_big h,h.log,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

end LinearArboricity.Terminal.Scores
