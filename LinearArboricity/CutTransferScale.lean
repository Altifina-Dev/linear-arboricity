import LinearArboricity.CutTransferLayer

/-! Conversion between constant vertex masses and ordinary cut ratios. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {U V X Y : Type*} [Fintype X] [Fintype Y]
    {W : U → V → ℝ} {μ c γ : ℝ} {L : Side U X} {R : Side V Y} {D : X → Y → ℝ}

omit [Fintype X] [Fintype Y] in
theorem rect_scale (hl : ∀ x, L.mass x = μ) (hr : ∀ y, R.mass y = μ)
    (hd : ∀ x y, D x y = c * W (L.row x) (R.row y)) (T : Finset X) (S : Finset Y) :
    c * rect W L R T S = μ^2 * rect D (unitSide X) (unitSide Y) T S := by
  simp only [rect, unitSide, id_eq, level, hl, hr, mul_sum, hd]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  ring

theorem Expands.rescale (h : Expands W L R γ) (hl : ∀ x, L.mass x = μ) (hr : ∀ y, R.mass y = μ)
    (hm : 0 < μ) (hc : 0 ≤ c) (hd : ∀ x y, D x y = c * W (L.row x) (R.row y)) :
    Expands D (unitSide X) (unitSide Y) (γ*c/μ) := by
  intro T S
  have he := mul_le_mul_of_nonneg_left (h T S) hc
  have hu (T : Finset X) (S : Finset Y) :
      total L T + total R S = μ * (total (unitSide X) T + total (unitSide Y) S) := by
    rw [constant_total hl, constant_total hr, constant_total (μ := 1) (fun _ ↦ rfl),
      constant_total (μ := 1) (fun _ ↦ rfl)]
    ring
  rw [hu, hu, ← mul_min_of_nonneg _ _ hm.le, crossing, mul_add, rect_scale hl hr hd,
    rect_scale hl hr hd, ← mul_add] at he
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  unfold crossing
  apply le_of_mul_le_mul_left _ hm
  linarith only [he]

theorem Expands.raw (h : Expands W L R γ) (hl : ∀ x, L.mass x = 1) (hr : ∀ y, R.mass y = 1)
    (hc : 0 < c) (hd : ∀ x y, D x y = W (L.row x) (R.row y) / c) :
    Expands D (unitSide X) (unitSide Y) (γ/c) := by
  have hh (x y) : D x y = (1/c) * W (L.row x) (R.row y) := by
    rw [hd, div_mul_eq_mul_div, one_mul]
  simpa only [div_one, mul_one_div] using h.rescale hl hr zero_lt_one (one_div_pos.mpr hc).le hh

end LinearArboricity.Cut
