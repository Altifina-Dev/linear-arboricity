import LinearArboricity.Packets

/-! Scale comparisons at the first cost. -/

open Real

namespace LinearArboricity.Splitting
open Scale

variable {d q : ℕ} {n : ℝ}

theorem log_capacity (p : Pool.Large d) :
    4 * (log d ^ 1100) ≤ (d : ℝ) / L2 d := by
  have hp := p.regular.pos
  have hu : L2 d ^ 3 ≤ d := by
    apply le_trans _ p.sizes.last
    have ht : L2 d ≤ Scale.E 4 d :=
      exp_le_exp.mpr (pow_le_pow_right₀ p.sizes.base_one (by decide : 2 ≤ 4))
    exact (pow_le_pow_right₀ p.regular.one (show 3 ≤ 2*5000 by decide)).trans
      (pow_le_pow_left₀ hp.le ht _)
  have he := (pow_le_pow_right₀ p.sizes.log_degree.le (show 1100 ≤ 5000 by decide)).trans
    p.sizes.log_le
  rw [le_div_iff₀ hp]
  apply le_trans _ hu
  rw [show (L2 d)^3 = L2 d * L2 d * L2 d by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only [p.regular.scale]) he
      (by positivity) hp.le) hp.le

theorem initial_lower (p : Pool.Large d) (hn : (d : ℝ) / L2 d ≤ 2*n+1) :
    log d ^ 1100 ≤ n ∧ (d : ℝ) / L2 d ≤ 4*n := by
  have he := log_capacity p
  have hh := one_le_pow₀ p.sizes.log_degree.le (n := 1100)
  constructor <;> linarith only [he,hh,hn]

theorem initial_out (p : Pool.Large d) (hn : (d : ℝ) / L2 d ≤ 2*n+1) :
    Body.cutoff d ≤ n * exp (-(base d)^2/2) := by
  have hp := p.regular.pos
  have hh := initial_lower p hn
  have ho : 1 ≤ n := (one_le_pow₀ p.sizes.log_degree.le).trans hh.1
  have ht : 4 ≤ L2 d ^ 9 := by
    have hu := pow_le_pow_right₀ p.regular.one (show 1 ≤ 9 by decide)
    rw [pow_one] at hu
    linarith only [p.regular.scale,hu]
  calc
    Body.cutoff d ≤ n * (1/L2 d) := by
      unfold Body.cutoff
      have hb := (div_le_iff₀ hp).mp hh.2
      have he := mul_le_mul_of_nonneg_right ht (show 0 ≤ n * L2 d by
        exact mul_nonneg (by linarith only [ho]) hp.le)
      field_simp
      linarith only [hb,he]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by linarith only [ho])
      rw [one_div,L2,Scale.E,← exp_neg,exp_le_exp]
      linarith only [sq_nonneg (base d)]

theorem initial_size (p : Pool.Large d) (he : d = 2*q+1) : (d : ℝ) / L2 d ≤ q := by
  have hp := p.regular.pos
  have hh : (1:ℝ) ≤ q := by
    have hh := p.sizes.degree
    have ht : 1 < d := by exact_mod_cast hh
    exact_mod_cast (show 1 ≤ q by omega)
  have hd : (d : ℝ) = 2 * q + 1 := by exact_mod_cast he
  rw [div_le_iff₀ hp,hd]
  nlinarith only [p.regular.scale,hh]

end LinearArboricity.Splitting
