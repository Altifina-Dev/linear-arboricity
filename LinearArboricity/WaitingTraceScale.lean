import LinearArboricity.WaitingTrace

/-! The polynomial cost of coding a trace is absorbed by the margin
between log 2 and 2/3. -/

open Real

namespace LinearArboricity.Terminal.Trace

lemma log_two : (67:ℝ)/100 ≤ log 2 := by
  have ha := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((95:ℝ)/91)⁻¹ by norm_num)
  rw [Real.log_inv] at ha
  have hb := Real.log_le_log (by norm_num : (0:ℝ) < (95/91)^16)
    (show (95/91 : ℝ)^16 ≤ 2 by norm_num)
  rw [Real.log_pow] at hb
  norm_num at ha hb
  linarith only [ha,hb]

lemma cost_le {N D t K d : ℕ} (hN : N+1 ≤ d^K) (hD : D+1 ≤ d^K)
    (hd : 2 ≤ d) (hl : 300*(1+7*(K:ℝ)) ≤ log d) (ht : (log d)^3 ≤ t) :
    cost N D t ≤ exp (-(2/3)*(log d)^3) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : 1 ≤ log d := by linarith only [hl,Nat.cast_nonneg (α := ℝ) K]
  have h1 : (N:ℝ)+1 ≤ (d:ℝ)^K := by exact_mod_cast hN
  have h2 : (D:ℝ)+1 ≤ (d:ℝ)^K := by exact_mod_cast hD
  have h3 : (2:ℝ) ≤ d := by exact_mod_cast hd
  refine le_trans (b := d * ((d:ℝ)^K)^5 * ((d:ℝ)^K)^2 * (1/2)^t)
    (by unfold cost; gcongr) ?_
  rw [← Real.log_le_iff_le_exp (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,one_div,Real.log_inv]
  push_cast
  have hh : 300*(1+7*(K:ℝ))*log d ≤ (log d)^3 := by
    refine (mul_le_mul_of_nonneg_right hl (by linarith only [he])).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ he (by decide)
  have hv := mul_le_mul_of_nonneg_right log_two (Nat.cast_nonneg (α := ℝ) t)
  linarith only [hh,hv,ht]

end LinearArboricity.Terminal.Trace
