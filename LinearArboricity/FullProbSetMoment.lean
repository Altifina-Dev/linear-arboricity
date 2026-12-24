import LinearArboricity.FullProbCorrelation

/-! A Poisson moment bound by exposing membership in S one element at a time.
The sign of exp z − 1 compensates for the reversed ordering when z is negative. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

variable {Ω : Type*} {S : Finset Ω} {i : Ω} {k : ℕ}

lemma exchange_exp (hi : i ∉ S) (z : ℝ) (j : Ω) (U) (hj : j ∉ U) :
    (exp z-1)*exp (z*size S U) ≤ (exp z-1)*exp (z*size S (exchange i j U)) := by
  have he := exchange_size hi hj
  rcases le_total 0 z with h|h
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he h))
      (sub_nonneg.mpr (one_le_exp_iff.mpr h))
  exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left he h))
    (sub_nonpos.mpr (exp_le_one_iff.mpr h))

lemma insert_exp (hi : i ∉ S) (z : ℝ) (U : Finset Ω) :
    exp (z*size (insert i S) U) =
      exp (z*size S U) + hit i U * ((exp z-1)*exp (z*size S U)) := by
  rw [insert_size hi,mul_add,exp_add]
  by_cases hu : i ∈ U <;> simp [hit,hu]
  ring

variable [Fintype Ω]

lemma set_moment (hk : k ≤ Fintype.card Ω) (z : ℝ) (S : Finset Ω) :
    average (lot Ω k) (fun U => exp (z*size S U)) ≤
      exp ((exp z-1)*average (lot Ω k) (size S)) := by
  induction S using Finset.induction_on with
  | empty =>
    have ht := onSet_total (lot_nonempty hk)
    rw [show (size (∅ : Finset Ω)) = fun _ => 0 by ext; simp [size]]
    simp [average,mean_const ht]
  | @insert i S hi ih =>
    let F (U) := exp (z*size S U)
    let w := onSet (lot Ω k)
    have hz : 0 ≤ mean w F := sum_nonneg fun U _ =>
      mul_nonneg (onSet_nonneg _ _) (exp_pos _).le
    have hh := avg_negative hk (exchange_exp hi z)
    have he : size (insert i S) = fun U => hit i U + size S U := funext (insert_size hi)
    simp_rw [insert_exp hi z,he]
    unfold average at hh ⊢
    rw [mean_add,mean_add,mul_add,exp_add]
    refine le_trans (add_le_add_left hh _) ?_
    rw [mul_mean]
    calc
      _ = ((exp z-1)*mean w (hit i)+1) * mean w F := by unfold F w; ring
      _ ≤ exp ((exp z-1)*mean w (hit i)) * mean w F :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hz
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (exp_pos _).le

end LinearArboricity.FullProb
