import LinearArboricity.ChoiceMoment
import LinearArboricity.CutTestHoeffding

/-! Sharp bounded differences on finite product spaces. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Sampling

open LocalLemma

variable {J A : Type*} [Fintype J] [Fintype A] {p : J → A → ℝ}
    {f : (J → A) → ℝ} {c : J → ℝ} {t h u : ℝ} {s : Finset J}

private theorem partial_hoeffding (hw : ∀ j b, 0 ≤ p j b) (hs : ∀ j, ∑ b, p j b = 1)
    (hc : Changes f s c) (x : J → A) :
    mean (weight p) (fun y ↦ exp (t * f (mix s x y))) ≤
      exp (t * mean (weight p) (fun y ↦ f (mix s x y)) +
        t^2/8 * ∑ j ∈ s, c j ^ 2) := by
  have hn (y) : 0 ≤ weight p y := prod_nonneg fun j _ ↦ hw j _
  have hu := weight_sum hs
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he (y) : mix ∅ x y = x := by ext; simp [mix]
    simp only [he, sum_empty, mul_zero, add_zero, mean_const hu]
    exact le_rfl
  | @insert j s hj ih =>
    let g (y : J → A) := mean (weight p) fun z ↦ f (mix s (mix {j} x y) z)
    have hdiff (y y') : |g y - g y'| ≤ c j := by
      refine mean_diff hn hu fun z ↦ hc j (mem_insert_self _ _) _ _ ?_
      intro k hk
      simp [mix, hk]
    have hb := finite_hoeffding hn hu (f := fun y ↦ t * g y) (c := |t| * c j)
      (fun y z ↦ by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hdiff y z) (abs_nonneg _))
    rw [mul_mean, mul_pow, sq_abs, show t^2 * c j ^ 2 / 8 = t^2 / 8 * c j ^ 2 by ring] at hb
    have hc' : Changes f s c := fun i hi ↦ hc i (mem_insert_of_mem hi)
    rw [mean_insert hs s j x (fun y ↦ exp (t * f y)), mean_insert hs s j x f]
    refine le_trans (mean_le hn (fun y ↦ ih hc' (mix {j} x y))) ?_
    change mean (weight p) (fun y ↦ exp (t * g y + t^2/8 * ∑ i ∈ s, c i ^ 2)) ≤
      exp (t * mean (weight p) g + t^2/8 * ∑ i ∈ insert j s, c i ^ 2)
    simp_rw [Real.exp_add (t * g _)]
    rw [mean_mul, sum_insert hj, mul_add (t^2/8), ← add_assoc, Real.exp_add (_ + _)]
    exact mul_le_mul_of_nonneg_right hb (exp_pos _).le

theorem product_hoeffding (hw : ∀ j b, 0 ≤ p j b) (hs : ∀ j, ∑ b, p j b = 1)
    (hr : Reads f s) (hc : Changes f s c) :
    mean (weight p) (fun y ↦ exp (t * f y)) ≤
      exp (t * mean (weight p) f + t^2/8 * ∑ j ∈ s, c j ^ 2) := by
  have hn : (univ : Finset (J → A)).Nonempty := by
    by_contra h
    have hu := weight_sum hs
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hu
    exact zero_ne_one hu
  obtain ⟨a, _⟩ := hn
  have he (y) : f (mix s a y) = f y := hr _ _ fun j hj ↦ by simp [mix, hj]
  simpa only [he] using partial_hoeffding hw hs hc a

theorem hoeffding_tail (hw : ∀ j b, 0 ≤ p j b) (hs : ∀ j, ∑ b, p j b = 1)
    (hr : Reads f s) (hc : Changes f s c) (ht : 0 ≤ t)
    (hh : h + t^2 / 8 * (∑ j ∈ s, c j ^ 2) ≤ t * u)
    (bad : (J → A) → Prop) [DecidablePred bad]
    (he : ∀ x, bad x → u ≤ |f x - mean (weight p) f|) :
    mean (weight p) (fun x ↦ if bad x then 1 else 0) ≤ 2 * exp (-h) := by
  let m := mean (weight p) f
  let F (z : ℝ) (x : J → A) := exp (z * f x) * exp (-z * m - t * u)
  have hb (z : ℝ) (hz : |z| = t) : mean (weight p) (F z) ≤ exp (-h) := by
    unfold F
    rw [mean_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (product_hoeffding hw hs hr hc (t := z)) (exp_pos _).le) ?_
    have hz' : z^2 = t^2 := by rw [← hz, sq_abs]
    rw [← exp_add, hz', exp_le_exp]
    unfold m
    linarith only [hh]
  have hl (x) : (if bad x then 1 else 0 : ℝ) ≤ F t x + F (-t) x := by
    have hpos (z) : 0 ≤ F z x := mul_nonneg (exp_pos _).le (exp_pos _).le
    split
    · rename_i hx
      rcases le_abs.mp (he x hx) with h₁ | h₂
      · refine le_trans ?_ (le_add_of_nonneg_right (hpos _))
        unfold F m
        rw [← exp_add, Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left h₁ ht]
      · refine le_trans ?_ (le_add_of_nonneg_left (hpos _))
        unfold F m
        rw [← exp_add, Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left h₂ ht]
    · exact add_nonneg (hpos _) (hpos _)
  refine le_trans (mean_le (fun _ ↦ prod_nonneg fun _ _ ↦ hw _ _) hl) ?_
  rw [mean_add, two_mul]
  exact add_le_add (hb _ (abs_of_nonneg ht)) (hb _ (by rw [abs_neg, abs_of_nonneg ht]))

end LinearArboricity.Sampling
