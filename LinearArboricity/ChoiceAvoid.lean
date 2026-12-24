import LinearArboricity.ChoiceProduct

/-! Local lemma with the overlap and probability bounds used in §6.2. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Sampling

open LocalLemma

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A] {p : J → A → ℝ} {h : ℝ}

theorem simultaneous (hw : ∀ j b, 0 ≤ p j b) (hs : ∀ j, ∑ b, p j b = 1)
    (hh : 100 ≤ h) (bad : I → (J → A) → Prop) (read : I → Finset J)
    (hr : ∀ i x y, (∀ j ∈ read i, x j = y j) → (bad i x ↔ bad i y))
    (hrow : ∀ i, ((read i).card : ℝ) ≤ exp (10 * h))
    (hcol : ∀ j, ((univ.filter fun i ↦ j ∈ read i).card : ℝ) ≤ exp (10 * h))
    (hp : ∀ i, mean (weight p) (fun x ↦ if bad i x then 1 else 0) ≤ 2 * exp (-(h^2))) :
    ∃ x, ∀ i, ¬bad i x := by
  let col j := univ.filter fun i ↦ j ∈ read i
  let N i := (read i).biUnion col
  have hn (i) : ((N i).card : ℝ) ≤ exp (20 * h) := by
    calc
      _ ≤ ((∑ j ∈ read i, (col j).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _j ∈ read i, exp (10 * h) := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun j _ ↦ hcol j
      _ ≤ exp (10 * h) * exp (10 * h) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hrow i) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hb : 4 * exp (-(h^2)) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    nlinarith [Real.add_one_le_exp (h^2)]
  have he (i k) (_ : i ≠ k) (hi : i ∉ N k) : Disjoint (read i) (read k) := by
    exact disjoint_left.mpr fun j hj hj' ↦ hi
      (mem_biUnion.mpr ⟨j, hj', mem_filter.mpr ⟨mem_univ _, hj⟩⟩)
  refine avoid p hw hs bad read hr N he _ (by positivity) hb ?_ ?_
  · intro i
    refine le_trans (mul_le_mul_of_nonneg_right (hn i) (by positivity)) ?_
    rw [mul_left_comm, ← exp_add, show 20 * h + -(h^2) = -(h^2 - 20 * h) by ring,
      exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    nlinarith [Real.add_one_le_exp (h^2 - 20 * h)]
  · intro i
    linarith only [hp i]

end LinearArboricity.Sampling
