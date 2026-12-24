import LinearArboricity.SupportScale
import LinearArboricity.CoinMargins

/-! Scale comparisons for the test of the error after the walk. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Body

universe u

variable {V J : Type u} [Fintype V] [Fintype J] {F : SimpleGraph V} {h : V → ℝ}
    {S : V → Finset J} {D K : ℕ} {a b : ℝ} {x : V}

omit [Fintype J] in
theorem walk_margin (g : Transfer.Large K D) {R : Finset J} {w : J → ℝ}
    (hp : ∀ j ∈ R, 0 ≤ w j) (hb : ∀ j ∈ R, w j ≤ 1 / Transfer.scale D^10)
    (ht : ∑ j ∈ R, w j ≤ D) :
    Test (log D ^ 60) R w (1/Transfer.scale D^4) := by
  have hd := g.cover.pos
  have hh := g.one.trans g.d_le
  have hs : 0 < Transfer.scale D := zero_lt_one.trans_le hh
  have hlog := g.pos
  have he : 4 * (log D)^60 * D ≤ Transfer.scale D := by
    have hl := (Real.log_le_sub_one_of_pos hd).trans (sub_le_self _ zero_le_one)
    calc
      _ ≤ (D : ℝ)^2 * (D : ℝ)^60 * D := by
        have : (4 : ℝ) ≤ (D : ℝ)^2 := by nlinarith only [g.two]
        gcongr
      _ ≤ _ := by
        rw [← pow_add,← pow_succ]
        exact pow_le_pow_right₀ g.one (show 2+60+1 ≤ Transfer.r0 by decide)
  refine sufficient (by positivity) (by positivity) hp hb ht (by positivity) ?_ ?_
  · field_simp
    linarith only [he,mul_le_mul_of_nonneg_left g.one (show 0 ≤ log D ^ 60 by positivity),
      show 0 ≤ log D ^ 60 by positivity,show Transfer.scale D ≤ Transfer.scale D^6 from
        by simpa using pow_le_pow_right₀ hh (show 1 ≤ 6 by decide)]
  · field_simp
    exact he.trans (by simpa using pow_le_pow_right₀ hh (show 1 ≤ 2 by decide))

theorem limit_row (g : Transfer.Large K D) :
    Transfer.limit D ≤ exp (4 * log D ^ 2) := by
  have hh := g.control.1
  unfold Transfer.limit
  rw [exp_le_exp,div_le_iff₀ (by linarith : 0 < log (log D))]
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (log D)),sq_nonneg (log D)]

theorem limit_col (g : Transfer.Large K D) :
    Transfer.limit D ≤ exp (log D ^ 50) := by
  apply le_trans (limit_row g)
  rw [exp_le_exp]
  have hl := g.log
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ log D) (sq_nonneg _))
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by decide)

end LinearArboricity.Splitting
