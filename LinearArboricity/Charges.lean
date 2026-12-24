import LinearArboricity.Avoid

/-! Local lemma for sums with bounds on the expected contribution at a
coordinate and at a block. This lets one combine a very large family of
witnesses with ordinary bad events. -/

open Finset
open scoped Classical

namespace LinearArboricity.LocalLemma

variable {I J K : Type*}

theorem lower_product {b : I → ℝ} (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (S : Finset I) :
    1 - ∑ i ∈ S, b i ≤ ∏ i ∈ S, (1 - b i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    rw [prod_insert h,sum_insert h]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hb i).2))
    linarith only [mul_nonneg (hb i).1 (sum_nonneg (s := S) (fun j _ => (hb j).1))]

variable [Fintype I]

noncomputable def near (g : I → K) (S : I → Finset J) (i : I) :=
  univ.filter fun k => g k = g i ∨ ¬ Disjoint (S k) (S i)

theorem charge {g : I → K} {S : I → Finset J} {w : I → ℝ} {a b : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hg : ∀ k, ∑ i with g i = k, w i ≤ a)
    (hS : ∀ j, ∑ i with j ∈ S i, w i ≤ b) (i : I) :
    ∑ k ∈ near g S i, w k ≤ a + (S i).card * b := by
  apply le_trans (b := (∑ k with g k = g i, w k) + ∑ j ∈ S i, ∑ k with j ∈ S k, w k)
  · simp only [near,sum_filter]
    rw [sum_comm (s := S i),← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have hpos (j : J) (_ : j ∈ S i) : 0 ≤ if j ∈ S k then w k else 0 := by
      split <;> simp [hw]
    by_cases h : g k = g i
    · rw [if_pos (.inl h),if_pos h]
      exact le_add_of_nonneg_right (sum_nonneg hpos)
    simp only [h, false_or,if_false,zero_add]
    split
    · rename_i hn
      obtain ⟨j,hj,hji⟩ := not_disjoint_iff.mp hn
      simpa only [if_pos hj] using single_le_sum hpos hji
    · exact sum_nonneg hpos
  · apply add_le_add (hg _)
    simpa using sum_le_sum (s := S i) (fun j _ => hS j)

end LinearArboricity.LocalLemma
