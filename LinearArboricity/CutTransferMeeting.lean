import LinearArboricity.CutTransferProfile

/-! The two masses arriving at a common middle layer give almost uniform path weights. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} [Fintype U] [Nonempty U] {ζ : ℝ} {k l : ℕ} {f g : U → ℝ}

omit [Nonempty U] in
theorem dot_upper (f g : U → ℝ) :
    2 * ∑ u, f u * g u ≤ normSq f + normSq g := by
  rw [normSq, normSq, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun u _ ↦ by linarith only [sq_nonneg (f u - g u)]

theorem dot_lower (f g : U → ℝ) :
    4*((∑ u, f u) + (∑ u, g u)) - 4 ≤
      Fintype.card U * (normSq f + normSq g + 2 * ∑ u, f u * g u) := by
  let n : ℝ := Fintype.card U
  have hn : 0 < n := by unfold n; positivity
  have he (u) : 4*n*(f u + g u) - 4 ≤
      n^2 * (f u ^ 2 + g u ^ 2 + 2 * (f u * g u)) := by
    linarith only [sq_nonneg (n*(f u + g u) - 2)]
  have hu := sum_le_sum (s := univ) (fun u _ ↦ he u)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum] at hu
  apply le_of_mul_le_mul_left _ hn
  unfold normSq
  unfold n at *
  linarith only [hu]

theorem Profile.meeting (p : Profile ζ k f) (q : Profile ζ l g) (h : Mixing ζ)
    (hn : (Fintype.card U : ℝ) ≤ exp ζ) (hk : k+1 ≤ ⌈ζ^3⌉₊) (hl : l+1 ≤ ⌈ζ^3⌉₊)
    (hk' : ζ^3/6 - 2 ≤ k) (hl' : ζ^3/6 - 2 ≤ l) :
    (1-1/√ζ) / Fintype.card U ≤ ∑ u, f u * g u ∧
      ∑ u, f u * g u ≤ (1+1/√ζ) / Fintype.card U := by
  have hp := h.pos
  have hh : 21*(1/ζ) ≤ 1/√ζ := by
    rw [mul_one_div, div_le_div_iff₀ hp (sqrt_pos.mpr hp)]
    have hr : 21 ≤ √ζ := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith only [h.large])
    linarith only [mul_le_mul_of_nonneg_right hr (sqrt_nonneg ζ), Real.sq_sqrt hp.le]
  have hc : (0:ℝ) < Fintype.card U := by positivity
  have hf := p.middle h hk' hn
  have hg := q.middle h hl' hn
  rw [le_div_iff₀ hc, div_le_iff₀ hc]
  constructor
  · linarith only [hf, hg, hh, dot_lower f g,
      (abs_le.mp (p.range h hk)).1, (abs_le.mp (q.range h hl)).1]
  · linarith only [hf, hg, hh, h.inv.1, mul_le_mul_of_nonneg_left (dot_upper f g) hc.le]

end LinearArboricity.Cut
