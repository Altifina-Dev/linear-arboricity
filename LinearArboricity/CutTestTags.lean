import LinearArboricity.CutTestLinear
import LinearArboricity.WaitingLinear

/-! The tag increments meet the bounds on entries and squared influences in §9.1. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

open Sampling TagTest

variable {U V J : Type*} [Fintype U] [Fintype V] [Fintype J]
    {W : U → V → ℝ} {r t k b : ℝ} {j : ℕ} {g : U → ℝ}
    {m : U → J → ℕ} {c : U → J → ℝ}

omit [Fintype V] in
theorem tag_entries (a : Data m c k b) (x : J → Bool) (u : U) : |inc c k x u| ≤ 1 := by
  have hp := a.pos
  rw [inc, abs_div, abs_of_pos (by positivity : 0 < 2*k), div_le_one (by positivity)]
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ (a.rows u))
  refine sum_le_sum fun i _ ↦ ?_
  have h : |TagTest.sign (x i)| = 1 := by unfold TagTest.sign; split <;> norm_num
  rw [abs_mul, h, mul_one]
  exact a.coeff u i

theorem tag_influences (w : Bounds W r t) (a : Data m c k b) (hr : 36 ≤ r) (hk : 1 ≤ k)
    (hb : b ≤ r^8) (hg : g ∈ vectors W t j) : Influences r t j g (inc c k) := by
  have hp := a.pos
  have hq := a.bound
  refine w.influences hg (b := 2*b/k) (by positivity) ?_ (a.linear g)
  rw [← mul_div_assoc, div_le_iff₀ hp]
  have h := mul_le_mul hr hb hq.le w.pos.le
  exact le_trans (by linarith only [h] : 18 * (2*b) ≤ r^9)
    (le_mul_of_one_le_right (pow_nonneg w.pos.le _) hk)

end LinearArboricity.Cut
