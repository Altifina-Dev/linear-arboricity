import LinearArboricity.Batch

/-! Repeated variables in different sums. Their copies share the same
random inputs. Only the expected masses are added. -/

open Finset
open scoped Classical

namespace LinearArboricity.LocalLemma

universe u

variable {J : Type u} {A : Type*} [Fintype J] [Fintype A]
    {p : J → A → ℝ} {a b c d t : ℝ} {P Q : (J → A) → Prop}

variable {I K : Type u} [Fintype I] [Fintype K]

theorem repeated (R : K → Finset I) (S : I → Finset J) (X : I → (J → A) → ℝ)
    (hx : ∀ i x, 0 ≤ X i x)
    (hr : ∀ i x y, (∀ j ∈ S i, x j = y j) → X i x = X i y)
    (hg : ∀ k, ∑ i ∈ R k, mean (weight p) (X i) ≤ a)
    (hS : ∀ j, (∑ k, ∑ i ∈ R k, if j ∈ S i then mean (weight p) (X i) else 0) ≤ b)
    (ht : 0 ≤ t) (hd : ∀ k, ∀ i ∈ R k, ((S i).card : ℝ) ≤ t) :
    Batch p (fun x => ∀ k, (∑ i ∈ R k, X i x) < 1) a b t := by
  let T (u : K × I) := if u.2 ∈ R u.1 then S u.2 else ∅
  let Y (u : K × I) (x : J → A) := if u.2 ∈ R u.1 then X u.2 x else 0
  have he (u) : mean (weight p) (Y u) =
      if u.2 ∈ R u.1 then mean (weight p) (X u.2) else 0 := by
    by_cases h : u.2 ∈ R u.1 <;> simp [Y,h,mean]
  have group (f : K × I → ℝ) (k) :
      ∑ u : K × I with u.1 = k, f u = ∑ i, f (k,i) := by
    simp [sum_filter,Fintype.sum_prod_type_right]
  refine ⟨K × I,K,inferInstance,inferInstance,Prod.fst,T,Y,?_,?_,?_,?_,?_,?_⟩
  · intro u x
    unfold Y
    split <;> simp [hx]
  · intro u x y h
    by_cases h' : u.2 ∈ R u.1
    · simp [Y,h',hr u.2 x y (by simpa [T,h'] using h)]
    · simp [Y,h']
  · intro k
    rw [group]
    simp_rw [he]
    simpa [← sum_filter] using hg k
  · intro j
    rw [sum_filter,Fintype.sum_prod_type]
    apply le_trans _ (hS j)
    apply sum_le_sum
    intro k _
    conv_rhs => rw [← show univ.filter (· ∈ R k) = R k by ext; simp, sum_filter]
    refine sum_le_sum fun i _ => ?_
    rw [he]
    by_cases h : i ∈ R k <;> simp [T,h]
  · intro u
    unfold T
    split
    · exact hd _ _ ‹_›
    · simpa using ht
  · intro x h k
    have hh := h k
    rw [group] at hh
    simpa [Y,← sum_filter] using hh

end LinearArboricity.LocalLemma
