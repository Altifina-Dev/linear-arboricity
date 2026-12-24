import LinearArboricity.WaitingWeighted

/-! Combine the traces, the tag tests, the score tests and the
large-side tests in the same experiment. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.LocalLemma

universe u

variable {F : Type u} [Fintype F] {A : Type*} [Fintype A]
    {p : F → A → ℝ} {a b C : ℝ} {N : ℕ} {P Q : (F → A) → Prop}

theorem RootTests.weighted (h : RootTests p P b C) : Weighted p P b C := by
  obtain ⟨I,_,S,X,w,hx,hr,hm,hw,hrow,hcol,hP⟩ := h
  refine ⟨I,inferInstance,S,X,w,hx,hr,hw,?_,hcol,hP⟩
  intro i
  refine (hm i).trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left ((hrow i).trans (exp_le_exp.mpr
    (by linarith only [(hw i).2]))) (hw i).1

theorem DirectTests.weighted (h : DirectTests p P b N) (hp : ∀ f a, 0 ≤ p f a)
    (hc : 0 ≤ C) (hrow : 2*b + N*C ≤ 1/4) : Weighted p P (2*b) C := by
  obtain ⟨I,_,S,X,hx,hr,hs,hb,hh⟩ := h
  let w i := 2 * mean (weight p) (X i)
  have hn (i) : 0 ≤ mean (weight p) (X i) :=
    sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => hp _ _) (hx i x)
  have hu (i) : w i + (S i).card*C ≤ 1/4 := by
    obtain ⟨j,hj⟩ := (hs i).1
    have hh := single_le_sum (f := fun i => mean (weight p) (X i))
      (s := univ.filter fun i => j ∈ S i)
      (fun i _ => hn i) (mem_filter.mpr ⟨mem_univ i,hj⟩)
    exact (add_le_add (mul_le_mul_of_nonneg_left (hh.trans (hb j)) (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs i).2) hc)).trans hrow
  refine ⟨I,inferInstance,S,X,w,hx,hr,?_,?_,?_,hh⟩
  · intro i
    exact ⟨mul_nonneg (by norm_num) (hn i),
      by linarith only [hu i,mul_nonneg (Nat.cast_nonneg (α := ℝ) (S i).card) hc]⟩
  · intro i
    have he : 1/2 ≤ exp (-2*(w i + (S i).card*C)) := by
      linarith only [hu i,Real.add_one_le_exp (-2*(w i + (S i).card*C))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he
      (show 0 ≤ w i from mul_nonneg (by norm_num) (hn i)))
    unfold w
    exact le_of_eq (by ring)
  · intro j
    unfold w
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hb j) (by norm_num)

theorem jointly (h : RootTests p P a C) (h' : DirectTests p Q b N)
    (hp : ∀ f x, 0 ≤ p f x) (ht : ∀ f, ∑ x, p f x = 1)
    (hc : 0 ≤ C) (hrow : 2*b + N*C ≤ 1/4) (hcol : a + 2*b ≤ C) :
    ∃ x, 0 < weight p x ∧ P x ∧ Q x :=
  (h.weighted.and (h'.weighted hp hc hrow)).choose hp ht hcol

end LinearArboricity.LocalLemma
