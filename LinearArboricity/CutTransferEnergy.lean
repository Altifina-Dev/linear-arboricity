import LinearArboricity.CutTransferCoarea

/-! The squared-difference inequality from §11.1 for a finite weighted edge set. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {Z K : Type*} [Fintype Z] [Fintype K] {x y : K → Z} {w : K → ℝ}
    {γ : ℝ} {f : Z → ℝ}

noncomputable def energy (x y : K → Z) (w : K → ℝ) (f : Z → ℝ) :=
  ∑ e, w e * (f (x e) - f (y e))^2

def UpperDegrees (x y : K → Z) (w : K → ℝ) :=
  ∀ f : Z → ℝ, (∑ e, w e * (f (x e)^2 + f (y e)^2)) ≤ (3/2) * ∑ z, f z ^2

private theorem abs_square (γ a b : ℝ) :
    6*γ*|a^2-b^2| ≤ 9*(a-b)^2 + 2*γ^2*(a^2+b^2) := by
  rw [sq_sub_sq, abs_mul]
  have hh := sq_nonneg (3*|a-b| - γ*|a+b|)
  rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at hh
  linarith only [hh, mul_nonneg (sq_nonneg γ) (sq_nonneg (a-b))]

theorem SmallCuts.function (h : SmallCuts x y w γ) (hw : ∀ e, 0 ≤ w e)
    (hu : UpperDegrees x y w) (hg : 0 ≤ γ) (hf : ∀ z, 0 ≤ f z)
    (hs : (supportOf f).card ≤ (supportOf f)ᶜ.card) :
    γ^2/3 * ∑ z, f z ^ 2 ≤ energy x y w f := by
  have he : supportOf (fun z ↦ f z ^ 2) = supportOf f := by
    ext z
    rw [mem_supportOf, mem_supportOf]
    exact ⟨fun h ↦ lt_of_le_of_ne (hf z) (by intro hz; simp [← hz] at h),
      fun h ↦ pow_pos h _⟩
  have hc := h.coarea (fun z ↦ sq_nonneg (f z)) (by rw [he]; exact hs)
  have hh : 6*γ*variation x y w (fun z ↦ f z ^ 2) ≤ 9*energy x y w f +
      2*γ^2*(∑ e, w e * (f (x e)^2 + f (y e)^2)) := by
    rw [variation, energy, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e _ ↦ ?_
    linarith only [mul_le_mul_of_nonneg_left (abs_square γ (f (x e)) (f (y e))) (hw e)]
  linarith only [hh, mul_le_mul_of_nonneg_left hc hg,
    mul_le_mul_of_nonneg_left (hu f) (sq_nonneg γ)]

theorem SmallCuts.centered (h : SmallCuts x y w γ) (hw : ∀ e, 0 ≤ w e)
    (hu : UpperDegrees x y w) (hg : 0 ≤ γ) (f : Z → ℝ) :
    ∃ c : ℝ, γ^2/3 * ∑ z, (f z - c)^2 ≤ energy x y w f := by
  obtain ⟨c, hl, hr⟩ := median f
  refine ⟨c, ?_⟩
  have ha := h.function hw hu hg (f := upperPart f c) (fun _ ↦ le_max_right _ _)
    (by rw [upper_support]; exact hr)
  have hb := h.function hw hu hg (f := lowerPart f c) (fun _ ↦ le_max_right _ _)
    (by rw [lower_support]; exact hl)
  simp_rw [← part_sum f c]
  rw [sum_add_distrib, mul_add]
  refine le_trans (add_le_add ha hb) ?_
  rw [energy, energy, ← sum_add_distrib]
  exact sum_le_sum fun e _ ↦ by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (part_difference f c _ _) (hw e)

theorem squares_shift (f : Z → ℝ) (c : ℝ) :
    ∑ z, (f z - c)^2 = (∑ z, f z ^ 2) - 2*(∑ z, f z)*c + Fintype.card Z * c^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul]

theorem SmallCuts.cheeger (h : SmallCuts x y w γ) (hw : ∀ e, 0 ≤ w e)
    (hu : UpperDegrees x y w) (hg : 0 ≤ γ) (hz : ∑ z, f z = 0) :
    γ^2/3 * ∑ z, f z ^ 2 ≤ energy x y w f := by
  obtain ⟨c, hc⟩ := h.centered hw hu hg f
  rw [squares_shift, hz, mul_zero, zero_mul, sub_zero] at hc
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity)) hc

end LinearArboricity.Cut
