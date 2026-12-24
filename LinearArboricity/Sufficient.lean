import LinearArboricity.RowBatch

/-! A sufficient condition in terms of the largest coefficient and
the sum of the coefficients of a row. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Splitting
open LocalLemma Sampling

universe u

variable {J : Type u} [Fintype J] {I : Type u} [Fintype I]
    {p a t c b v : ℝ} {w : J → ℝ} {S : Finset J}

omit [Fintype J] in
theorem sufficient (ha : 0 < a) (hv : 0 < v) (hw : ∀ j ∈ S, 0 ≤ w j)
    (hb : ∀ j ∈ S, w j ≤ b) (hs : ∑ j ∈ S, w j ≤ c)
    (hb' : 0 ≤ b) (h1 : 2*a*b ≤ v) (h2 : 4*a*b*c ≤ v^2) :
    Test a S w v := by
  refine ⟨hw, 2*a/v, by positivity, ?_, ?_⟩
  · intro j hj
    rw [div_mul_eq_mul_div,div_le_one hv]
    exact (mul_le_mul_of_nonneg_left (hb j hj) (by positivity)).trans h1
  have hh : ∑ j ∈ S, w j ^ 2 ≤ b*c := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hb')
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hb j hj) (hw j hj)
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (sq_nonneg _)))
  field_simp
  nlinarith only [h2]

omit [Fintype J] in
theorem count_test (ha : 0 < a) (S : Finset J) (hv : 2*a ≤ v)
    (hh : 4*a*S.card ≤ v^2) : Test a S (fun _ => 1) v :=
  sufficient ha (by linarith) (fun _ _ => zero_le_one)
    (b := 1) (c := S.card) (fun _ _ => le_rfl) (by simp) zero_le_one
    (by simpa using hv) (by simpa using hh)

end LinearArboricity.Splitting
