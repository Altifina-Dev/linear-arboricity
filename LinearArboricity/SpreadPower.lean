import LinearArboricity.SpreadScale
import LinearArboricity.OrientRegion

/-! Uniform spreading to any fixed negative power of the degree. -/

open Real
open scoped Classical

namespace LinearArboricity.Diffusion
open Scale

variable {d r : ℕ}

theorem small_power (g : Growth (40 * (r+1000)) d) :
    (2 * width d) ^ time d * d ≤ 1 / (d : ℝ)^r := by
  have hh := large_base g
  have hb : 4000 ≤ base d := by linarith only [hh,Nat.cast_nonneg (α := ℝ) r]
  have hl := lt_trans zero_lt_one g.log_degree
  have hd := lt_trans zero_lt_one g.degree
  have he : 2 * width d ≤ exp (-(base d)^2 / 16) := by
    have hc : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    apply le_trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    nlinarith only [hb]
  have hm := (time_bound g).2.1
  have ht := mul_le_mul_of_nonneg_right hm (show (0 : ℝ) ≤ r+1 by positivity)
  have hg := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (time d : ℝ) * base d from mul_nonneg (Nat.cast_nonneg _) (by linarith))
  rw [le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) (exp_pos _).le) he _) hd.le) (by positivity))
  rw [← exp_nat_mul]
  rw [show (d : ℝ)^r = exp (r * log d) by rw [exp_nat_mul,exp_log hd]]
  conv_lhs => lhs; rhs; rw [← exp_log hd]
  rw [← exp_add,← exp_add,exp_le_one_iff]
  linarith only [ht,hg,show 0 ≤ (time d : ℝ)*base d from
    mul_nonneg (Nat.cast_nonneg _) (by linarith only [hb])]

theorem spread {V : Type*} [Fintype V] {T : V → V → ℝ} {h : V → ℝ}
    {B : ℕ → Finset V} (g : Growth (40 * (r+1000)) d)
    (z : Balls T B) (c : Chain T h) (R : V → V → Prop)
    (hr : ∀ x ∈ B (time d), ∀ y ∈ B (time d), T x y ≠ 0 → (R x y ↔ ¬ R y x))
    (hf : ∀ x ∈ B (time d), ∑ y ∈ B (time d) with R x y, T x y ≤
      2 * log d ^ 500 * exp (-(base d)^2 / 2))
    {x y : V} (hx : x ∈ B 0) (hmin : 1 ≤ h x) (hmax : h y ≤ d) :
    steps T (time d) x y ≤ 1 / (d : ℝ)^r := by
  have hw : 0 < width d := exp_pos _
  have reg := orient c hw R hr (fun v hv => (hf v hv).trans (width_bound g))
  exact (z.spread c (by positivity) reg hx hmin hmax g.degree.le).trans (small_power g)

end LinearArboricity.Diffusion
