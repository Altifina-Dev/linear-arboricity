import LinearArboricity.FullProbMoment

/-! Independent draws may have different finite alphabets. A one-coordinate
moment estimate lifts to arbitrary functions by averaging the coordinates
still to be exposed. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

variable {J : Type*} {A : J → Type*} [Fintype J] [∀ j, Fintype (A j)]
    {p : ∀ j, A j → ℝ} {a b : J → ℝ} {t : ℝ} {X : (∀ j, A j) → ℝ}

lemma redraw (hs : ∀ j, ∑ v, p j v = 1) (s : Finset J) (X : (∀ j, A j) → ℝ) :
    mean (weight p) (fun x => mean (weight p) (fun y => X (mix s x y))) =
      mean (weight p) X := by
  let Ω := ∀ j, A j
  let F (z : Ω × Ω) := weight p z.1 * (weight p z.2 * X z.1)
  have he (z : Ω × Ω) : F (flip s z) = weight p z.1 * (weight p z.2 * X (mix s z.1 z.2)) := by
    unfold F
    rw [← mul_assoc,weight_flip,mul_assoc]
    rfl
  have hh := Equiv.sum_comp (invol (A := A) s).toPerm F
  change (∑ z, F (flip s z)) = ∑ z, F z at hh
  simp_rw [he] at hh
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  have hmass : ∑ x : Ω, weight p x = 1 := weight_sum hs
  simp only [F,← mul_sum,← sum_mul,hmass,one_mul] at hh
  exact hh

lemma expose (hs : ∀ j, ∑ v, p j v = 1) (s : Finset J) (j : J) (x : ∀ j, A j)
    (X : (∀ j, A j) → ℝ) :
    mean (weight p) (fun y => X (mix (insert j s) x y)) =
      mean (weight p) (fun y => mean (weight p) (fun z => X (mix s (mix {j} x y) z))) := by
  rw [← redraw hs s (fun y => X (mix (insert j s) x y))]
  have he (y z : ∀ j, A j) :
      mix (insert j s) x (mix s y z) = mix s (mix {j} x y) z := by
    funext k
    by_cases hk : k ∈ s <;> simp [mix,hk]
  simp only [he]

def Changes (X : (∀ j, A j) → ℝ) (a : J → ℝ) :=
  ∀ j x y, (∀ k, k ≠ j → x k = y k) → |X x - X y| ≤ a j

lemma lift_moment (hw : ∀ j v, 0 ≤ p j v) (hs : ∀ j, ∑ v, p j v = 1) (hc : Changes X a)
    (step : ∀ (j : J) (g : (∀ j, A j) → ℝ),
      (∀ y y', y j = y' j → g y = g y') → (∀ y y', |g y - g y'| ≤ a j) →
      mean (weight p) (fun y => exp (t*g y)) ≤ exp (t*mean (weight p) g + b j)) :
    mean (weight p) (fun y => exp (t*X y)) ≤ exp (t*mean (weight p) X + ∑ j, b j) := by
  have hn (y) : 0 ≤ weight p y := prod_nonneg fun j _ => hw j _
  have hu := weight_sum hs
  have hh (s : Finset J) (x : ∀ j, A j) :
      mean (weight p) (fun y => exp (t * X (mix s x y))) ≤
        exp (t*mean (weight p) (fun y => X (mix s x y)) + ∑ j ∈ s, b j) := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have he (y) : mix ∅ x y = x := by ext; simp [mix]
      simp only [he,sum_empty,add_zero,mean_const hu]
      exact le_rfl
    | @insert j s hj ih =>
      let g (y : ∀ j, A j) := mean (weight p) fun z => X (mix s (mix {j} x y) z)
      have hd (y y') : |g y - g y'| ≤ a j := by
        refine mean_diff hn hu fun z => hc j _ _ ?_
        intro k hk
        simp [mix,hk]
      have he (y y' : ∀ j, A j) (hy : y j = y' j) : g y = g y' := by
        have he' : mix {j} x y = mix {j} x y' := by
          funext k
          by_cases hk : k = j
          · subst k; simp [mix,hy]
          · simp [mix,hk]
        simp only [g,he']
      rw [expose hs s j x (fun y => exp (t*X y)),expose hs s j x X]
      refine le_trans (mean_le hn (fun y => ih (mix {j} x y))) ?_
      change mean (weight p) (fun y => exp (t*g y + ∑ i ∈ s, b i)) ≤
        exp (t*mean (weight p) g + ∑ i ∈ insert j s, b i)
      simp_rw [Real.exp_add (t * g _)]
      rw [mean_mul,sum_insert hj,← add_assoc,Real.exp_add (_ + _)]
      exact mul_le_mul_of_nonneg_right (step j g he hd) (exp_pos _).le
  have ho : (univ : Finset (∀ j, A j)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hu
    exact zero_ne_one hu
  obtain ⟨x,_⟩ := ho
  have he (y) : mix univ x y = y := by ext; simp [mix]
  simpa only [he] using hh univ x

/-- Lemma 3.1, with one finite range and one distribution per coordinate. -/
theorem bounded_differences (hw : ∀ j v, 0 ≤ p j v) (hs : ∀ j, ∑ v, p j v = 1)
    (hc : Changes X a) (ha : 0 < ∑ j, a j ^ 2) (ht : 0 < t) :
    deviation (weight p) X t ≤ 2*exp (-2*t^2/(∑ j, a j ^ 2)) := by
  have hn (y) : 0 ≤ weight p y := prod_nonneg fun j _ => hw j _
  refine gaussian hn ht ha fun z => ?_
  rw [mul_sum]
  refine lift_moment hw hs hc fun j g _ hg => ?_
  have hb := finite_hoeffding hn (weight_sum hs) (f := fun y => z*g y) (c := |z| * a j)
    (fun y y' => by
      rw [← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (hg y y') (abs_nonneg _))
  rwa [mul_mean,mul_pow,sq_abs,show z^2*a j^2/8 = z^2/8*a j^2 by ring] at hb

end LinearArboricity.FullProb
