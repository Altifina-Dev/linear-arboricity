import LinearArboricity.CountGoal

/-! The two error bounds imply exact fractional sums at the copies. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential

universe u

variable {V J I : Type u} [Fintype V] [Fintype J] [Fintype I] {F : SimpleGraph V}
    {h n : V → ℝ} {S : V → Finset J} {R : I → Finset J} {D K : ℕ} {a c x : ℝ}

omit [Fintype V] [Fintype J] in
theorem error_eq (p : ℝ) (u : J → Bool) (hc : ∀ y, h y + (S y).card = n y) :
    normalized n h (fun y => hits (S y) u true) p = initialError S h p u := by
  funext y
  unfold normalized initialError hits centered
  simp only [one_mul,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← hc y]
  ring

theorem error_small (hx : 0 < x) (hh : 0 < a) (hn : b/(2*x^500) ≤ a) :
    copyMargin x b / a ≤ 1 / x^4 := by
  unfold copyMargin
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hn
  linarith only [mul_le_mul_of_nonneg_right hn (pow_nonneg hx.le 4)]

omit [Fintype J] in
theorem exact_sums (g : Transfer.Large K D) (f : Flexible F h)
    (hl : 1/4 ≤ a) (hu : a ≤ 3/4) {z : J → Bool}
    (hc : ∀ y, h y + (S y).card = n y) (hn : ∀ y, n y/(2*log D^500) ≤ h y)
    (hs : Deviations a S (fun y => copyMargin (log D) (n y)) z)
    (hw : ∀ y, |act (steps (walk F h) (time D)) (initialError S h a z) y| ≤
      1 / Transfer.scale D^4)
    (hr : ∀ x, ∑ y, steps (walk F h) (time D+1) x y ≤ 1-1/Transfer.scale D^3) :
    ∃ w, Correct F n h (fun y => hits (S y) z true) a w := by
  apply f.assign_stage g hl hu _ _ hr
  · intro y
    rw [error_eq a z hc,initialError,abs_div,abs_of_pos (f.pos y),← hit_dev _ _ _ true]
    exact (div_le_div_of_nonneg_right (hs y true) (f.pos y).le).trans
      (error_small g.pos (f.pos y) (hn y))
  · rwa [error_eq a z hc]

end LinearArboricity.Splitting
