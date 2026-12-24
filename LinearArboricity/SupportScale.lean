import LinearArboricity.AssignStage

/-! The local transfer tests have the prescribed support and overlap. -/

open Real

namespace LinearArboricity.Diffusion
open Scale

variable {K D : ℕ}

theorem support_scale (g : Transfer.Large K D) :
    (((D+1)^time D * D : ℕ) : ℝ) ≤ Transfer.limit D := by
  have he : (D : ℝ)+1 ≤ (D : ℝ)^2 := by nlinarith only [g.two]
  have hl := g.pos
  have hd := g.cover.pos
  have hb : 1 ≤ base D := g.growth.base_one
  have hp := lt_of_lt_of_le zero_lt_one hb
  have ht : (time D : ℝ) ≤ log D / base D := Nat.floor_le (by positivity)
  have ht' := (le_div_iff₀ hp).mp ht
  have hn : base D ≤ log D :=
    (log_le_sub_one_of_pos hl).trans (sub_le_self _ zero_le_one)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _)
    hd.le)
  rw [← pow_mul,← pow_succ,Transfer.limit,← log_le_iff_le_exp (by positivity),
    Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  apply (le_div_iff₀ hp).mpr
  linarith only [mul_le_mul_of_nonneg_right ht' hl.le,mul_le_mul_of_nonneg_right hn hl.le]

theorem overlap_scale (g : Transfer.Large K D) :
    ((2 * (D+1)^time D : ℕ) : ℝ) ≤ Transfer.limit D := by
  apply le_trans _ (support_scale g)
  apply Nat.cast_le.mpr
  rw [Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ (by exact_mod_cast g.two)

theorem scale_small (g : Transfer.Large K D) :
    2 * (1 / (D : ℝ)^(20*Transfer.r0)) ≤ 1 / Transfer.scale D^10 := by
  have he := g.two.trans g.d_le
  have hp : 0 < Transfer.scale D := by linarith
  have hh : 2 ≤ Transfer.scale D ^ 10 :=
    he.trans (by simpa using pow_le_pow_right₀ (g.one.trans g.d_le) (show 1 ≤ 10 by decide))
  rw [Nat.mul_comm, pow_mul]
  change 2 * (1 / Transfer.scale D ^ 20) ≤ 1 / Transfer.scale D ^ 10
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show 20 = 10+10 by rfl,pow_add]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

end LinearArboricity.Diffusion
