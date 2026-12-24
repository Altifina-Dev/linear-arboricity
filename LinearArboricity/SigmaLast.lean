import LinearArboricity.Sigma

/-! The terminal weight of each witness is at least one, whereas the
allowed total weight is strictly smaller than one. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {E : Finset (Sym2 V)}
    {D K j g : ℕ} {a α k m : ℝ}

theorem sigma_last (h : Transfer.Large K D) (hj : (j : ℝ) ≤ log D ^ 2)
    (hm : 0 < m) : 1 ≤ sigma D j m m := by
  have hp := h.pos
  have hl := h.log
  have he : (j : ℝ) * (4 * chance D) ≤ 1/2 := by
    apply le_trans (mul_le_mul_of_nonneg_right hj
      (mul_nonneg (by norm_num) (chance_bounds h).1))
    unfold chance
    field_simp
    have hh := pow_le_pow_right₀ (by linarith : 1 ≤ log D) (show 1 ≤ 498 by decide)
    rw [pow_one] at hh
    linarith
  have hh : (1 + 4*chance D)^j ≤ 2 := by
    have hc : 0 ≤ chance D := (chance_bounds h).1
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (show 1 + 4*chance D ≤ exp (4*chance D) by
        simpa [add_comm] using add_one_le_exp (4*chance D)) j)
    rw [← exp_nat_mul]
    apply le_trans (exp_le_exp.mpr he)
    have ht := (le_abs_self _).trans
      (Real.abs_exp_sub_one_sub_id_le (by norm_num : |(1 : ℝ)/2| ≤ 1))
    linarith
  have := (chance_bounds h).1
  rw [sigma,le_div_iff₀ (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right hh hm.le

theorem beta_last (h : Transfer.Large K D) (hj : (j : ℝ) ≤ log D ^ 2) :
    beta D j < 1 := by
  have hh : 1 ≤ log (L2 D) := by
    rw [L2,Scale.E,log_exp]
    exact one_le_pow₀ h.growth.base_one
  have he : log D ^ 75 ≤ (excess D : ℝ) := Nat.le_ceil _
  have hp := h.pos
  have hl := h.log
  have hv := pow_le_pow_right₀ (by linarith : 1 ≤ log D) (show 6 ≤ 75 by decide)
  have hc : 6 * log D ^ 5 < log D ^ 6 := by
    rw [show log D ^ 6 = log D * log D ^ 5 from pow_succ' _ 5]
    exact mul_lt_mul_of_pos_right (by linarith only [hl] : 6 < log D) (pow_pos hp 5)
  rw [beta,exp_lt_one_iff]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (excess D)),
    mul_le_mul_of_nonneg_right hj (pow_nonneg hp.le 3),he,hv,hc]

theorem scarce (h : Transfer.Large K D) (hj : (j : ℝ) ≤ log D ^ 2)
    (hm : 0 < m) {x : V} {H : SimpleGraph V} (hle : H ≤ G)
    (hE : ∀ e ∈ H.edgeSet, e ∈ E)
    (hφ : phi G x (excess D) g E (sigma D j m m) ≤ beta D j)
    {U : Finset V} (hr : Returns H x g U) : U.card < 2 * excess D :=
  terminal hle hE (sigma_last h hj hm) (hφ.trans_lt (beta_last h hj)) hr

end LinearArboricity.Splitting
