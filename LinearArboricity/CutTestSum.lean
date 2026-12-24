import LinearArboricity.CutTestBasic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The sum of the square roots of the failure bounds in §3.6. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

variable {U V : Type*} [Fintype U] [Fintype V] {W : U → V → ℝ} {r t : ℝ} {k : ℕ}

noncomputable def testWeight (r t : ℝ) (k : ℕ) := √2 * exp (-(k * √t / r^22))

theorem testWeight_pos (r t : ℝ) (k : ℕ) : 0 < testWeight r t k := by
  unfold testWeight
  positivity

theorem testWeight_sq (r t : ℝ) (k : ℕ) :
    testWeight r t k ^ 2 = 2 * exp (-(2 * k * √t / r^22)) := by
  rw [testWeight, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq, ← exp_add]
  congr 2
  ring

namespace Bounds

variable (b : Bounds W r t)
include b

theorem room : 4*r + 4 ≤ √t / r^22 := by
  have hr := b.pos
  have h : 4*r + 4 ≤ r^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) b.large 3
    linarith only [mul_le_mul_of_nonneg_right hh hr.le, b.large]
  refine h.trans ((pow_le_pow_right₀ b.one (by decide : 4 ≤ 28)).trans ?_)
  rw [le_div_iff₀ (by positivity), ← pow_add]
  exact b.root

theorem cost (hk : 0 < k) :
    exp (2*r*k) * testWeight r t k ≤ exp (-(√t/(2*r^22))) * (1/2)^k := by
  have he : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hs : √2 ≤ exp 1 := (by norm_num [Real.sqrt_le_iff] : √(2:ℝ) ≤ 2).trans he
  have hi : exp (-1) ≤ 1/2 := by rw [Real.exp_neg, inv_eq_one_div]; gcongr
  have hh := pow_le_pow_left₀ (exp_pos _).le hi k
  rw [← Real.exp_nat_mul] at hh
  unfold testWeight
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs
    (exp_pos _).le) (exp_pos _).le) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp, mul_div_assoc, mul_comm 2 (r^22),
    ← div_div]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [hk', b.room, mul_le_mul_of_nonneg_right b.room (show (0:ℝ) ≤ k by positivity),
    mul_le_mul_of_nonneg_left (sub_nonneg.mpr hk') (show 0 ≤ √t / r^22 by positivity)]

theorem cost_le_one (hk : 0 < k) : testWeight r t k ≤ 1 := by
  have hr := b.pos
  have ha : 1 ≤ exp (2*r*k) := one_le_exp_iff.mpr (by positivity)
  have he : exp (-(√t/(2*r^22))) ≤ 1 := exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity))
  calc
    _ ≤ exp (2*r*k) * testWeight r t k := le_mul_of_one_le_left (testWeight_pos _ _ _).le ha
    _ ≤ _ := (b.cost hk).trans (mul_le_one₀ he (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))

theorem failure_sum (m : ℕ) :
    (∑ j ∈ range m, exp (2*r*(↑(j+1) : ℝ)) * testWeight r t (j+1)) ≤
      exp (-(√t/(2*r^22))) := by
  have hs : ∑ j ∈ range m, ((1:ℝ)/2)^(j+1) = 1 - (1/2)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring
  refine le_trans (sum_le_sum (fun j _ ↦ b.cost (Nat.succ_pos j))) ?_
  rw [← mul_sum, hs]
  exact mul_le_of_le_one_right (exp_pos _).le (by linarith [show (0:ℝ) ≤ (1/2)^m by positivity])

theorem cut_failure :
    (∑' j : ℕ, exp (2*r*(↑(j+1) : ℝ)) * testWeight r t (j+1)) ≤
      exp (-(√t/(2*r^22))) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ mul_nonneg (exp_pos _).le (testWeight_pos _ _ _).le)
    b.failure_sum

theorem weight_sum (m : ℕ) :
    (∑ j ∈ range m, ∑ _g ∈ vectors W t (j+1), testWeight r t (j+1)) ≤
      exp (-(√t/(2*r^22))) := by
  refine le_trans ?_ (b.failure_sum m)
  refine sum_le_sum fun j _ ↦ ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (b.vectors_card _) (testWeight_pos _ _ _).le

end Bounds
end LinearArboricity.Cut
