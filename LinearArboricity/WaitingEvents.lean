import LinearArboricity.WaitingTests

/-! Sufficient conditions for a collection of tests with exponential
failure bounds to be combined with tests of other kinds. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.LocalLemma

universe u

variable {I J : Type u} [Fintype I] [Fintype J] {A : Type*} [Fintype A]
    {p : J → A → ℝ} {a b C : ℝ} {P : (J → A) → Prop}

theorem RootTests.of_events (S : I → Finset J) (bad : I → (J → A) → Prop) (h : I → ℝ)
    (hr : ∀ i x y, (∀ j ∈ S i, x j = y j) → (bad i x ↔ bad i y))
    (hf : ∀ i, mean (weight p) (fun x => if bad i x then 1 else 0) ≤ 2 * exp (-(h i)))
    (hc : 0 ≤ C) (hrow : ∀ i, 4*(1 + 2*(S i).card*C) ≤ h i)
    (hcol : ∀ j, ∑ i with j ∈ S i, exp (-(h i)/4) ≤ b)
    (hp : ∀ x, (∀ i, ¬bad i x) → P x) : RootTests p P b C := by
  let X i x : ℝ := if bad i x then 1 else 0
  have large (i) : 4 ≤ h i := by
    refine le_trans ?_ (hrow i)
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (S i).card) hc]
  refine ⟨I, inferInstance, S, X, fun i => exp (-(h i)/4), ?_, ?_, ?_, ?_, ?_, hcol, ?_⟩
  · intro i x
    unfold X
    split <;> norm_num
  · intro i x y he
    simp only [X, hr i x y he]
  · intro i
    refine (hf i).trans ?_
    have he : 2 ≤ exp (h i /2) := by
      linarith only [large i, Real.add_one_le_exp (h i /2)]
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
    rw [sq, ← exp_add, ← exp_add]
    exact le_of_eq (by congr 1; ring)
  · intro i
    refine ⟨(exp_pos _).le, ?_⟩
    change exp (-(h i)/4) ≤ 1/2
    rw [neg_div, exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by norm_num)]
    linarith only [large i, Real.add_one_le_exp (h i/4)]
  · intro i
    exact Real.exp_le_exp.mpr (by linarith only [hrow i])
  · intro x hall
    refine hp x fun i hi => ?_
    have hh := hall i
    simp [X, hi] at hh

omit [Fintype J] in
lemma total_weight {S : I → Finset J} {h : I → ℝ} {H N : ℝ}
    (j : J) (hn : ((univ.filter fun i => j ∈ S i).card : ℝ) ≤ N)
    (hh : ∀ i, H ≤ h i) :
    ∑ i with j ∈ S i, exp (-(h i)/4) ≤ N * exp (-H/4) := by
  refine le_trans (sum_le_sum (fun i _ => Real.exp_le_exp.mpr
    (show -(h i)/4 ≤ -H/4 by linarith only [hh i]))) ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn (exp_pos _).le

end LinearArboricity.LocalLemma
