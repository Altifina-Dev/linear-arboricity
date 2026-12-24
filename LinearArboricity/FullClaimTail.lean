import LinearArboricity.CutTransferRisk

/-! Scale comparison for the individual weighted-degree tail of §11.
The simultaneous choice only needed a weaker estimate. -/

open Real

namespace LinearArboricity.Cycles.StageRanks
open LinearArboricity.Scale

variable {d k : ℕ} {q : ℝ}

theorem StageSize.triple_tail (s : StageSize d k q) :
    2 * exp (-((meanDegree d k / height d ^ 8 / 2)^2 / (4 * (20 * k)))) ≤
      exp (-(L3 d ^ 100)) := by
  have hh : L3 d ^ 100 + 1 ≤ height d ^ 5 := by
    have hx : L3 d ^ 100 ≤ height d ^ 4 := by
      have hh := pow_le_pow_left₀ (pow_nonneg (by linarith only [s.three] : 0 ≤ L3 d) 25)
        s.high_enough 4
      rw [← pow_mul] at hh
      exact hh
    have hz := mul_le_mul_of_nonneg_right s.height_big (pow_nonneg s.pos.le 4)
    linarith only [hx,hz,one_le_pow₀ (n := 4) s.one]
  have h₀ : (k : ℝ) / height d ≤ meanDegree d k :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos s.large.regular.pos _)
      s.two).trans s.lower_mean
  have hk := s.positive
  have hp := s.pos
  have ht : 320 * height d ^ 23 ≤ (k : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right s.height_big (by positivity)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ s.one (by decide : 24 ≤ 200)).trans
      (s.height_power.le.trans (Payment.minimum_four s.large s.many))
  have hl : height d ^ 5 ≤ (meanDegree d k / height d ^ 8 / 2)^2 / (4 * (20 * k)) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (pow_le_pow_left₀
      (by positivity) (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h₀
        (pow_nonneg hp.le 8)) (by norm_num : (0:ℝ) ≤ 2)) 2) (by positivity))
    field_simp
    linarith only [ht]
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine le_trans (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le) ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [hl,hh])

end LinearArboricity.Cycles.StageRanks
