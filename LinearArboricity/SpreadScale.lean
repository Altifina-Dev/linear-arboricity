import LinearArboricity.Growth

/-! Scale of the walk in §9.2.2. The parameter r is the desired
exponent of the bound on a transition probability. -/

open Real

namespace LinearArboricity.Diffusion
open Scale

variable {d r : ℕ}

noncomputable def width (d : ℕ) := exp (-(base d)^2 / 8)
noncomputable def time (d : ℕ) := ⌊log d / base d⌋₊
noncomputable def chance (d : ℕ) := 1 / log d ^ 500

theorem large_base (g : Growth (40 * (r+1000)) d) : 32 * ((r : ℝ)+1) + 4000 ≤ base d := by
  have hh := g.log_log
  push_cast at hh
  linarith only [hh,Nat.cast_nonneg (α := ℝ) r]

theorem width_bound (g : Growth (40 * (r+1000)) d) :
    2 * log d ^ 500 * exp (-(base d)^2 / 2) ≤ width d ^ 2 := by
  have hh : 4000 ≤ base d := by linarith only [large_base g,Nat.cast_nonneg (α := ℝ) r]
  have hl := lt_trans zero_lt_one g.log_degree
  apply le_trans (b := exp 1 * exp (500 * base d) * exp (-(base d)^2 / 2))
  · have he : exp (500 * base d) = log d ^ 500 := by
      rw [show (500 : ℝ) = ((500 : ℕ) : ℝ) by norm_num,exp_nat_mul,base,exp_log hl]
    rw [he]
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    gcongr
  rw [← exp_add,← exp_add,width,← exp_nat_mul,Nat.cast_ofNat,exp_le_exp]
  nlinarith only [hh]

theorem time_bound (g : Growth (40 * (r+1000)) d) :
    1 ≤ time d ∧ log d ≤ 2 * time d * base d ∧ (time d : ℝ) * base d ≤ log d := by
  have hh : 1 ≤ base d := g.base_one
  have hb : 0 < base d := by linarith
  have hl := lt_trans zero_lt_one g.log_degree
  have hp : (1 : ℝ) ≤ log d / base d := by
    rw [le_div_iff₀ hb,one_mul]
    exact (log_le_sub_one_of_pos hl).trans (sub_le_self _ zero_le_one)
  have ha := Nat.lt_floor_add_one (log d / base d)
  have hm : (1 : ℝ) ≤ time d := by unfold time; by_contra! h; norm_cast at h; simp [show
      ⌊log d / base d⌋₊ = 0 by omega] at ha; linarith
  refine ⟨by exact_mod_cast hm,?_,(le_div_iff₀ hb).mp (Nat.floor_le (zero_le_one.trans hp))⟩
  apply (div_le_iff₀ hb).mp
  change log d / base d < (time d : ℝ) + 1 at ha
  linarith only [hm,ha]

end LinearArboricity.Diffusion
