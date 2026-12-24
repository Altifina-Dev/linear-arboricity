import LinearArboricity.Spread

/-! Useful bounds for the transition matrices before and after transfer. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

variable {h f : V → ℝ}

theorem Chain.power (c : Chain T h) (n : ℕ) (x : V) :
    ∑ y, steps T n x y ≤ 1 := by
  induction n generalizing x with
  | zero => simp [steps]
  | succ n ih =>
    simp only [steps]
    rw [sum_comm]
    apply le_trans _ (c.mass x)
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (c.nonneg _ _) (ih y)

theorem Chain.bound (c : Chain T h) (hf : ∀ x, |f x| ≤ a) (ha : 0 ≤ a)
    (n : ℕ) {x : V} (hr : ∑ y, steps T n x y ≤ b) :
    |act (steps T n) f x| ≤ b * a := by
  unfold act
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hr ha)
  rw [sum_mul]
  apply sum_le_sum
  intro y _
  rw [abs_mul,abs_of_nonneg (steps_pos c.nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (hf y) (steps_pos c.nonneg _ _ _)

theorem Chain.max (c : Chain T h) (hf : ∀ x, |f x| ≤ a) (ha : 0 ≤ a)
    (n : ℕ) (x : V) : |act (steps T n) f x| ≤ a := by
  simpa only [one_mul] using c.bound hf ha n (c.power n x)

theorem Chain.loss (c : Chain T h) (hf : ∀ x, |f x| ≤ a) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hr : ∀ x, ∑ y, steps T m x y ≤ b)
    (k : ℕ) (x : V) : |act (steps T (k*m)) f x| ≤ b^k * a := by
  induction k generalizing x with
  | zero => simpa [act_zero] using hf x
  | succ k ih =>
    rw [Nat.succ_mul,add_comm,act_add,pow_succ',mul_assoc]
    exact c.bound ih (by positivity) _ (hr x)

end LinearArboricity.Diffusion
