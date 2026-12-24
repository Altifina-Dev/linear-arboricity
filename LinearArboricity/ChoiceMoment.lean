import LinearArboricity.ChoiceProduct

/-!
# Bounded differences for finite random inputs

Use a baseline value of each coordinate. The contribution of a coordinate
to the exponential moment is proportional to the probability of deviating
from its baseline. For ordinary bounded differences that probability may
be bounded by one, and for rare trials by the probability of a mark.
-/

open scoped Classical
open Finset Real

namespace LinearArboricity.Sampling

open LocalLemma

variable {J A : Type*} [Fintype J] [Fintype A] {p : J → A → ℝ}
    {f : (J → A) → ℝ} {a : J → A} {q c : J → ℝ} {t : ℝ} {s : Finset J}

def Changes {J A : Type*} (f : (J → A) → ℝ) (s : Finset J) (c : J → ℝ) : Prop :=
  ∀ j ∈ s, ∀ x y, (∀ k, k ≠ j → x k = y k) → |f x - f y| ≤ c j

def Reads {J A : Type*} (f : (J → A) → ℝ) (s : Finset J) : Prop :=
  ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y

private theorem partial_moment (hw : ∀ j b, 0 ≤ p j b) (hs : ∀ j, ∑ b, p j b = 1)
    (hq : ∀ j, mean (p j) (fun b ↦ if b = a j then 0 else 1) ≤ q j)
    (hc : Changes f s c) (ht : ∀ j ∈ s, |t| * c j ≤ 1) (x : J → A) :
    mean (weight p) (fun y ↦ exp (t * f (mix s x y))) ≤
      exp (t * mean (weight p) (fun y ↦ f (mix s x y)) +
        t^2 * ∑ j ∈ s, q j * c j ^ 2) := by
  have hn (y) : 0 ≤ weight p y := prod_nonneg fun j _ ↦ hw j _
  have hu := weight_sum hs
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he (y) : mix ∅ x y = x := by ext; simp [mix]
    simp only [he, sum_empty, mul_zero, add_zero, mean_const hu]
    exact le_rfl
  | @insert j s hj ih =>
    let g (y : J → A) := mean (weight p) fun z ↦ f (mix s (mix {j} x y) z)
    have hdiff (y) : |g y - g a| ≤ c j := by
      refine mean_diff hn hu fun z ↦ hc j (mem_insert_self _ _) _ _ ?_
      intro k hk
      simp [mix, hk]
    have hsame (y : J → A) (hy : y j = a j) : g y = g a := by
      have he : mix {j} x y = mix {j} x a := by
        funext k
        by_cases hk : k = j <;> simp [mix, hk, hy]
      simp only [g, he]
    have hvar : mean (weight p) (fun y ↦ (g y - g a)^2) ≤ q j * c j ^ 2 := by
      refine le_trans (b := mean (weight p)
        (fun y ↦ (if y j = a j then 0 else 1) * c j ^ 2)) ?_ ?_
      · refine mean_le hn fun y ↦ ?_
        by_cases hy : y j = a j
        · simp [hsame y hy, hy]
        · rw [if_neg hy, one_mul, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdiff y) _
      · rw [mean_mul, mean_coordinate hs j (fun b ↦ if b = a j then 0 else 1)]
        exact mul_le_mul_of_nonneg_right (hq j) (sq_nonneg _)
    have hb := moment_step hn hu g t (g a) (q j * c j ^ 2)
      (fun y ↦ by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hdiff y) (abs_nonneg _)).trans (ht j (mem_insert_self _ _)))
      hvar
    have hc' : Changes f s c := fun i hi ↦ hc i (mem_insert_of_mem hi)
    have ht' : ∀ i ∈ s, |t| * c i ≤ 1 := fun i hi ↦ ht i (mem_insert_of_mem hi)
    rw [mean_insert hs s j x (fun y ↦ exp (t * f y)), mean_insert hs s j x f]
    refine le_trans (mean_le hn (fun y ↦ ih hc' ht' (mix {j} x y))) ?_
    change mean (weight p) (fun y ↦ exp (t * g y + t^2 * ∑ i ∈ s, q i * c i ^ 2)) ≤
      exp (t * mean (weight p) g + t^2 * ∑ i ∈ insert j s, q i * c i ^ 2)
    simp_rw [Real.exp_add (t * g _)]
    rw [mean_mul, sum_insert hj, mul_add (t^2), ← add_assoc, Real.exp_add (_ + _)]
    exact mul_le_mul_of_nonneg_right hb (exp_pos _).le

theorem difference_moment (hw : ∀ j b, 0 ≤ p j b) (hs : ∀ j, ∑ b, p j b = 1)
    (hq : ∀ j, mean (p j) (fun b ↦ if b = a j then 0 else 1) ≤ q j)
    (hr : Reads f s) (hc : Changes f s c) (ht : ∀ j ∈ s, |t| * c j ≤ 1) :
    mean (weight p) (fun y ↦ exp (t * f y)) ≤
      exp (t * mean (weight p) f + t^2 * ∑ j ∈ s, q j * c j ^ 2) := by
  have he (y) : f (mix s a y) = f y := hr _ _ fun j hj ↦ by simp [mix, hj]
  simpa only [he] using partial_moment hw hs hq hc ht a

end LinearArboricity.Sampling
