import LinearArboricity.ChoiceMean

/-!
# Integrating independent finite coordinates

A fresh independent vector can supply any subset of the random choices
without changing the distribution. This also splits a product expectation
into the iterated expectations used in a bounded differences estimate.
-/

open scoped Classical
open Finset Real

namespace LinearArboricity.Sampling

open LocalLemma

variable {J A : Type*} [Fintype J] [Fintype A] {p : J → A → ℝ}

theorem mean_mix (hs : ∀ j, ∑ a, p j a = 1) (s : Finset J) (f : (J → A) → ℝ) :
    mean (weight p) (fun x ↦ mean (weight p) (fun y ↦ f (mix s x y))) =
      mean (weight p) f := by
  let F (z : (J → A) × (J → A)) := weight p z.1 * (weight p z.2 * f z.1)
  have he (z) : F (flip s z) = weight p z.1 * (weight p z.2 * f (mix s z.1 z.2)) := by
    unfold F
    rw [← mul_assoc, weight_flip, mul_assoc]
    rfl
  have h := Equiv.sum_comp (invol (A := fun _ ↦ A) s).toPerm F
  change (∑ z, F (flip s z)) = ∑ z, F z at h
  simp_rw [he] at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [F, ← mul_sum, ← sum_mul, weight_sum hs, one_mul] at h
  exact h

theorem mean_coordinate (hs : ∀ j, ∑ a, p j a = 1) (i : J) (f : A → ℝ) :
    mean (weight p) (fun x ↦ f (x i)) = mean (p i) f := by
  let g (j : J) (a : A) := p j a * if j = i then f a else 1
  have he (x : J → A) : weight p x * f (x i) = ∏ j, g j (x j) := by
    unfold g
    rw [prod_mul_distrib]
    simp [weight]
  unfold mean
  simp_rw [he]
  rw [← Fintype.prod_sum g, ← mul_prod_erase _ _ (mem_univ i)]
  have ho : ∏ j ∈ univ.erase i, ∑ a, g j a = 1 := by
    refine prod_eq_one fun j hj ↦ ?_
    simp [g, (mem_erase.mp hj).1, hs]
  rw [ho, mul_one]
  simp [g]

theorem mean_insert (hs : ∀ j, ∑ a, p j a = 1) (s : Finset J) (j : J)
    (x : J → A) (f : (J → A) → ℝ) :
    mean (weight p) (fun y ↦ f (mix (insert j s) x y)) =
      mean (weight p) (fun y ↦ mean (weight p) (fun z ↦ f (mix s (mix {j} x y) z))) := by
  rw [← mean_mix hs s (fun y ↦ f (mix (insert j s) x y))]
  have he (y z : J → A) : mix (insert j s) x (mix s y z) = mix s (mix {j} x y) z := by
    funext k
    by_cases hk : k ∈ s
    · simp [mix, hk]
    · simp [mix, hk]
  simp only [he]

end LinearArboricity.Sampling
