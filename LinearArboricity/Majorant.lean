import LinearArboricity.DyadicMass

/-! The numerical estimate for each summand of the initial potential. -/

open Finset Real

namespace LinearArboricity.Potential

variable {s n m : ℕ} {d L σ : ℝ}

noncomputable def initialBound (s : ℕ) (L : ℝ) :=
  exp (-(s : ℝ) / 3 * log L)

theorem majorant (hs : s ≤ m) (hl : 1 ≤ L)
    (hscale : 4 * ((s : ℝ) + 1)^3 * exp 3 ≤ exp (2 / 3 * log L))
    (hσ : 0 ≤ σ) (hd : 0 < d) (h : σ ≤ 2 * L^3 / d) :
    ((m : ℝ)+1)^(3*s) * (d/L^4)^m * σ^m ≤ (1/2 : ℝ)^m * initialBound s L := by
  have hp := lt_of_lt_of_le zero_lt_one hl
  have hq : (d/L^4)*σ ≤ 2/L := by
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    exact le_of_eq (by field_simp)
  let t := -(1/3)*log L
  have ht : t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.log_nonneg hl)
  have he : exp (2/3*log L) = exp t * L := by
    conv_rhs => rhs; rw [← exp_log hp]
    rw [← exp_add]
    congr 1
    unfold t
    ring
  rw [he] at hscale
  have hb : (((s : ℝ) + 1)^3 * exp 3) * (2/L) ≤ (1/2) * exp t := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [hscale]
  rw [mul_assoc, ← mul_pow]
  apply le_trans (mul_le_mul (overhead hs) (pow_le_pow_left₀ (by positivity) hq m)
    (by positivity) (by positivity))
  rw [← mul_pow]
  apply le_trans (pow_le_pow_left₀ (by positivity) hb m)
  rw [mul_pow,← exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [initialBound,exp_le_exp]
  apply le_trans (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hs) ht)
  exact le_of_eq (by unfold t; ring)

end LinearArboricity.Potential
