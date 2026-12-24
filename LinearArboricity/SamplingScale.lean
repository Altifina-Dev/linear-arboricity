import LinearArboricity.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform thresholds for §4. The number of vertices does not occur. -/

open Finset Real Filter
open scoped Classical

namespace LinearArboricity.Sampling

structure Large (θ : ℝ) (d : ℕ) : Prop where
  degree : 32 ≤ d
  log_bound : 2 ≤ log d
  tests : (log d) ^ 201 ≤ (d : ℝ) ^ (0.04 : ℝ)
  tail : 8 * log d ≤ θ ^ 2 * (log d) ^ 201 / 1000000

theorem large_eventually {θ : ℝ} (ht : 0 < θ) :
    ∃ D : ℕ, ∀ d ≥ D, Large θ d := by
  have ha := (isLittleO_log_rpow_rpow_atTop 201 (by norm_num : (0 : ℝ) < 0.04)).def
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨A, hA⟩ := eventually_atTop.1 ha
  obtain ⟨B, hB⟩ := exists_nat_gt (max A (exp (max 2 (8000000 / θ ^ 2))))
  refine ⟨max B 32, fun d hd => ?_⟩
  obtain ⟨hb, hc⟩ := max_le_iff.mp hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he := hB.trans_le (show (B : ℝ) ≤ d by exact_mod_cast hb)
  obtain ⟨ha', he'⟩ := max_lt_iff.mp he
  obtain ⟨hl, hm⟩ := max_lt_iff.mp ((Real.lt_log_iff_exp_lt hd').mpr he')
  refine ⟨hc, hl.le, ?_, ?_⟩
  · have hg := hA _ ha'.le
    simp only [Real.norm_eq_abs, Real.rpow_ofNat, one_mul] at hg
    exact (le_abs_self _).trans (hg.trans_eq (abs_of_nonneg (by positivity)))
  · have hs : 1 ≤ log d := by linarith
    have hh : log d ≤ (log d) ^ 200 := by
      simpa only [pow_one] using pow_le_pow_right₀ hs (by decide : 1 ≤ 200)
    have h := (div_lt_iff₀ (sq_pos_of_pos ht)).mp (hm.trans_le hh)
    have hl' : 0 < log d := by linarith
    rw [pow_succ]
    linarith only [mul_lt_mul_of_pos_right h hl']

theorem Large.failure {θ n : ℝ} {d : ℕ} (h : Large θ d) (hn : (log d) ^ 201 ≤ n) :
    exp (-(θ ^ 2 * n) / 1000000) ≤ 1 / (d : ℝ)^8 := by
  have hc := h.degree
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : exp (8 * log d) = (d : ℝ)^8 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hd']
  rw [← he, one_div, ← exp_neg, exp_le_exp]
  linarith only [h.tail, mul_le_mul_of_nonneg_left hn (sq_nonneg θ)]

end LinearArboricity.Sampling
