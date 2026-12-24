import LinearArboricity.Charges

/-! Block and coordinate bounds suffice for simultaneous success. -/

open Finset
open scoped Classical

namespace LinearArboricity.LocalLemma

variable {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype A]

theorem simultaneous {p : J → A → ℝ} (hp : ∀ j a, 0 ≤ p j a) (ht : ∀ j, ∑ a, p j a = 1)
    (g : I → K) (S : I → Finset J) (X : I → (J → A) → ℝ)
    (hx : ∀ i x, 0 ≤ X i x)
    (hr : ∀ i x y, (∀ j ∈ S i, x j = y j) → X i x = X i y)
    {a b : ℝ} (hg : ∀ k, ∑ i with g i = k, mean (weight p) (X i) ≤ a)
    (hS : ∀ j, ∑ i with j ∈ S i, mean (weight p) (X i) ≤ b)
    (hd : ∀ i, a + (S i).card * b ≤ 1 / 4) :
    ∃ x, 0 < weight p x ∧ ∀ k, (∑ i with g i = k, X i x) < 1 := by
  let w i := mean (weight p) (X i)
  let β i := 2*w i
  have hw (i) : 0 ≤ w i := sum_nonneg fun x _ =>
    mul_nonneg (prod_nonneg fun _ _ => hp _ _) (hx i x)
  have hc (i) : ∑ k ∈ near g S i, β k ≤ 1/2 := by
    unfold β
    rw [← mul_sum]
    linarith only [(charge hw hg hS i).trans (hd i)]
  have hb (i) : 0 ≤ β i ∧ β i < 1 := by
    have hh (j) (_ : j ∈ near g S i) : 0 ≤ β j := mul_nonneg (by norm_num) (hw j)
    have hi : i ∈ near g S i := by simp [near]
    exact ⟨hh i hi,lt_of_le_of_lt ((single_le_sum hh hi).trans (hc i)) (by norm_num)⟩
  apply independent_inputs g p hp ht X hx S hr (near g S)
    (fun _ _ _ e => mem_filter.mpr ⟨mem_univ _,.inl e⟩) _ β hb
  · intro i
    have hprod := lower_product (fun j => ⟨(hb j).1,(hb j).2.le⟩) (near g S i)
    have hh : 1/2 ≤ ∏ k ∈ near g S i, (1 - β k) := by linarith only [hc i,hprod]
    exact le_trans (show mean (weight p) (X i) ≤ β i * (1/2) by
      change w i ≤ 2*w i * (1/2)
      linarith) (mul_le_mul_of_nonneg_left hh (hb i).1)
  · intro i k _ h
    exact of_not_not fun h' => h (mem_filter.mpr ⟨mem_univ _,.inr h'⟩)

end LinearArboricity.LocalLemma
