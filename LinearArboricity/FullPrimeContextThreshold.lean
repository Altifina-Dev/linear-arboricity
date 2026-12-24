import LinearArboricity.FullPrimeContext

/-! The estimates of Proposition 9.3 follow for independent lower
thresholds on the degree and ω, for every fixed K. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Waiting Sockets

variable {η : ℝ}

lemma context_scales (K : ℝ) (he : 0 < η) :
    ∃ (D : ℕ) (W : ℝ), 1 < W ∧ ∀ p : ℕ, D ≤ p → ∀ ω : ℝ, W ≤ ω →
      1 / log (↑(p+2:ℕ):ℝ)^((1:ℝ)/16) ≤ η ∧
      (iota ω)^((3:ℝ)/4)*p ≤ η*(↑(p+2:ℕ):ℝ)/2 ∧
      K*((p:ℝ)/ω+1) ≤ η^4*(↑(p+2:ℕ):ℝ)+100 := by
  obtain ⟨D,hD⟩ := exists_nat_gt (max (2*K/η^4) (exp ((1/η)^16)))
  let W := max (2*K/η^4) (exp ((2/η)^((16:ℝ)/3)))
  have hW : 1 < W := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) (le_max_right _ _)
  refine ⟨D,W,hW,?_⟩
  intro p hp ω hw
  obtain ⟨ha,hb⟩ := max_lt_iff.mp (hD.trans_le (Nat.cast_le.mpr hp))
  obtain ⟨hc,hd⟩ := max_le_iff.mp hw
  have hw' : 0 < ω := (zero_lt_one.trans hW).trans_le hw
  have hl : (2/η)^((16:ℝ)/3) ≤ log ω := (Real.le_log_iff_exp_le hw').mpr hd
  have hlog := (by positivity : 0 < (2/η)^((16:ℝ)/3)).trans_le hl
  have hη : iota ω ^ ((3:ℝ)/4) ≤ η/2 := by
    have hu := Real.rpow_le_rpow (by positivity) hl (by norm_num : (0:ℝ) ≤ 3/16)
    rw [← Real.rpow_mul (by positivity),show ((16:ℝ)/3)*(3/16) = 1 by norm_num,
      Real.rpow_one] at hu
    rw [iota,← Real.rpow_mul hlog.le,show (-(1:ℝ)/4)*(3/4) = -(3/16) by norm_num,
      Real.rpow_neg hlog.le]
    exact (by rw [← one_div]; exact (one_div_le_one_div_of_le (by positivity) hu).trans_eq (by field_simp))
  refine ⟨?_,?_,?_⟩
  · have hs : (1/η)^16 ≤ log (↑(p+2:ℕ):ℝ) := (Real.le_log_iff_exp_le (by positivity)).mpr
      (hb.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)))
    have hx := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ) ≤ 1/16)
    rw [← Real.rpow_natCast_mul (by positivity),show ((16:ℕ):ℝ)*(1/16) = 1 by norm_num,
      Real.rpow_one] at hx
    exact (one_div_le_one_div_of_le (by positivity) hx).trans_eq (by field_simp)
  · push_cast
    linarith only [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α := ℝ) p),he]
  · have hkw : K/ω ≤ η^4/2 := by
      rw [div_le_iff₀ hw']
      linarith only [(div_le_iff₀ (by positivity : 0 < η^4)).mp hc]
    rw [mul_add,mul_one,show K*((p:ℝ)/ω) = K/ω*p by ring]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hkw (Nat.cast_nonneg (α := ℝ) p),
      (div_lt_iff₀ (by positivity : 0 < η^4)).mp ha,pow_nonneg he.le 4]

end LinearArboricity.Payment.Prime
