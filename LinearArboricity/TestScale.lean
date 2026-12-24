import LinearArboricity.TestBudget

/-! Scale comparisons for the test budget at the manuscript's
parameters. In particular we allow a power of the expander order
with exponent as large as the square of the maximum family size. -/

open Real Finset
open scoped Classical

namespace LinearArboricity.Fragments
open Body Scale

variable {d n : ℕ}

theorem scale_range (h : Pool.Large d) : Range (L4 d) d := by
  have hp := h.regular.pos
  have hi : 1000 ≤ L2 d ^ 3 :=
    (show (1000:ℝ) ≤ 16^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num)
      h.regular.scale _)
  have he (m : ℕ) (hm : m ≤ 5000) : L2 d ^ m ≤ L4 d :=
    (pow_le_pow_right₀ h.regular.one hm).trans h.separate
  refine ⟨le_trans (by linarith only [hi]) (he 3 (by decide)),
    (pow_le_pow_right₀ h.one (by decide : 10 ≤ 33)).trans h.growth.four_le,?_⟩
  apply le_trans _ (he 4 (by decide))
  rw [pow_succ]
  have := h.growth.log_degree
  exact mul_le_mul hi h.log (by linarith) (by positivity)

theorem scale_width (h : Pool.Large d) (hn : (n : ℝ) ≤ L2 d^2000) :
    (n0 d : ℝ)^n ≤ width (L4 d) := by
  have hp := h.regular.pos
  have he : (0 : ℝ) < n0 d := (exp_pos _).trans_le (Nat.le_ceil _)
  rw [width,← Real.log_le_iff_le_exp (by positivity),Real.log_pow,le_div_iff₀ (by norm_num)]
  calc
    _ ≤ L2 d ^ 2000 * L2 d ^ 2001 * L2 d := by
      have := h.regular.scale
      have := h.regular.size
      have : 0 ≤ log (n0 d) := hp.le.trans h.scale
      gcongr
    _ = L2 d ^ 4002 := by rw [← pow_add,← pow_succ]
    _ ≤ L4 d := (pow_le_pow_right₀ h.regular.one (by decide : 4002 ≤ 5000)).trans
      h.separate

theorem scalar_scale (h : Pool.Large d) {s : ℝ} (hs : L4 d^10/2 ≤ s) :
    L4 d^5 ≤ s := by
  refine le_trans ?_ hs
  rw [le_div_iff₀ (by norm_num)]
  have he : 2 ≤ L4 d^5 := h.four.trans (le_self_pow₀ h.one (by decide))
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg h.pos.le 5)).trans_eq (by ring)

theorem cut_scale (h : Pool.Large d) {t : ℝ} (ht : L4 d^10/2 ≤ t) :
    36 ≤ L3 d ^ 9 ∧ (L3 d^9)^22 ≤ L4 d ∧ L4 d^4 ≤ √t := by
  have hh : 2 ≤ L3 d := (h.growth.one _).trans (Nat.le_ceil _)
  have he : 1 ≤ L3 d := by linarith
  refine ⟨le_trans (by norm_num : (36:ℝ) ≤ 2^9) (pow_le_pow_left₀ (by norm_num) hh _),
    ?_,Real.le_sqrt_of_sq_le ?_⟩
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ he (by decide : 9*22 ≤ 300)).trans h.costs.three_le
  · refine le_trans ?_ ht
    rw [le_div_iff₀ (by norm_num)]
    have hu := h.four.trans (le_self_pow₀ h.one (by decide : 2 ≠ 0))
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (by ring)

theorem cap_scale (h : Pool.Large d) :
    L2 d ^ 600 + 2 ≤ (L3 d ^ 9)^8 ∧ (L3 d ^ 9)^8 ≤ L4 d := by
  have hh : 2 ≤ L3 d := (h.growth.one _).trans (Nat.le_ceil _)
  have he : 1 ≤ L3 d := by linarith
  have ha : L2 d ^ 600 ≤ L3 d :=
    (pow_le_pow_right₀ h.regular.one (by decide : 600 ≤ 5000)).trans h.sizes.two_le
  rw [← pow_mul]
  constructor
  · apply le_trans _ (pow_le_pow_right₀ he (by decide : 2 ≤ 9*8))
    nlinarith only [hh,ha]
  · exact (pow_le_pow_right₀ he (by decide : 9*8 ≤ 300)).trans h.costs.three_le

end LinearArboricity.Fragments
