import LinearArboricity.Moments

/-! Elementary expectation and moment bounds for independent finite inputs. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Sampling

open LocalLemma

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {a : ℝ} {f g : Ω → ℝ}

theorem mean_const (hs : ∑ x, w x = 1) (a : ℝ) : mean w (fun _ ↦ a) = a := by
  rw [mean, ← sum_mul, hs, one_mul]

theorem mean_le (hw : ∀ x, 0 ≤ w x) (h : ∀ x, f x ≤ g x) :
    mean w f ≤ mean w g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (hw x)

theorem mean_add (w f g : Ω → ℝ) :
    mean w (fun x ↦ f x + g x) = mean w f + mean w g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (w f g : Ω → ℝ) :
    mean w (fun x ↦ f x - g x) = mean w f - mean w g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_mul (w f : Ω → ℝ) (a : ℝ) :
    mean w (fun x ↦ f x * a) = mean w f * a := by
  simp only [mean, ← mul_assoc, sum_mul]

theorem mul_mean (w f : Ω → ℝ) (a : ℝ) :
    mean w (fun x ↦ a * f x) = a * mean w f := by
  simp_rw [mul_comm a]
  exact mean_mul _ _ _

theorem mean_diff (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (h : ∀ x, |f x - g x| ≤ a) : |mean w f - mean w g| ≤ a := by
  rw [← mean_sub, abs_le]
  exact ⟨le_trans (mean_const hs _).symm.le
    (mean_le hw (fun x ↦ (abs_le.mp (h x)).1)),
    le_trans (mean_le hw (fun x ↦ (abs_le.mp (h x)).2)) (mean_const hs _).le⟩

theorem moment_step (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (f : Ω → ℝ) (t a v : ℝ) (ht : ∀ x, |t * (f x - a)| ≤ 1)
    (hv : mean w (fun x ↦ (f x - a)^2) ≤ v) :
    mean w (fun x ↦ exp (t * f x)) ≤ exp (t * mean w f + t^2 * v) := by
  have hb (x) : exp (t * f x) ≤
      (1 + t * (f x - a) + t^2 * (f x - a)^2) * exp (t * a) := by
    have hh := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (ht x))
    rw [← div_le_iff₀ (exp_pos _), ← exp_sub, ← mul_sub]
    linarith only [hh]
  refine le_trans (mean_le hw hb) ?_
  rw [mean_mul, mean_add, mean_add, mean_const hs, mul_mean, mean_sub, mean_const hs,
    mul_mean, ← le_div_iff₀ (exp_pos _), ← exp_sub]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]

end LinearArboricity.Sampling
