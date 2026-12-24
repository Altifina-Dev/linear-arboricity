import LinearArboricity.ChoiceMean

/-! Factorization for an arbitrary finite subset of coordinates. -/

open Finset
open scoped Classical

namespace LinearArboricity.LocalLemma

variable {J A : Type*} [Fintype J] [Fintype A] {p : J → A → ℝ}

theorem mean_product (ht : ∀ j, ∑ a, p j a = 1) (f : J → A → ℝ) (S : Finset J) :
    mean (weight p) (fun x => ∏ j ∈ S, f j (x j)) = ∏ j ∈ S, mean (p j) (f j) := by
  let g (j : J) (a : A) := p j a * if j ∈ S then f j a else 1
  have he (x : J → A) : weight p x * (∏ j ∈ S, f j (x j)) = ∏ j, g j (x j) := by
    unfold g
    rw [prod_mul_distrib,← prod_filter,show univ.filter (· ∈ S) = S by ext; simp]
    rfl
  change (∑ x : J → A, weight p x * ∏ j ∈ S, f j (x j)) = _
  simp_rw [he]
  have h (j : J) : ∑ a, g j a = if j ∈ S then mean (p j) (f j) else 1 := by
    by_cases hj : j ∈ S <;> simp [g,hj,mean,ht]
  rw [← Fintype.prod_sum g]
  simp_rw [h]
  rw [← prod_filter,show univ.filter (· ∈ S) = S by ext; simp]

end LinearArboricity.LocalLemma
