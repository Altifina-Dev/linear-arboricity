import LinearArboricity.Moments

/-! The walk on the copies. Stubs absorb mass and need no indices. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

noncomputable def act (T : V → V → ℝ) (f : V → ℝ) (x : V) := ∑ y, T x y * f y

noncomputable def steps (T : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, x, y => if y = x then 1 else 0
  | n+1, x, y => ∑ z, T x z * steps T n z y

theorem steps_pos (h : ∀ x y, 0 ≤ T x y) (n : ℕ) (x y : V) : 0 ≤ steps T n x y := by
  induction n generalizing x with
  | zero => rw [steps]; split <;> simp
  | succ n ih =>
    rw [steps]
    exact sum_nonneg fun z _ => mul_nonneg (h x z) (ih z)

theorem steps_mono (h : ∀ x y, 0 ≤ T x y) (hle : ∀ x y, T x y ≤ R x y)
    (n : ℕ) (x y : V) : steps T n x y ≤ steps R n x y := by
  induction n generalizing x with
  | zero => simp [steps]
  | succ n ih =>
    rw [steps,steps]
    exact sum_le_sum fun z _ => mul_le_mul (hle x z) (ih z) (steps_pos h _ _ _)
      ((h x z).trans (hle x z))

theorem steps_act (T : V → V → ℝ) (n : ℕ) (f : V → ℝ) :
    act (steps T (n+1)) f = act T (act (steps T n) f) := by
  funext x
  simp only [act,steps,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem act_zero (T : V → V → ℝ) (f : V → ℝ) : act (steps T 0) f = f := by
  funext x
  simp [act,steps]

theorem steps_add (T : V → V → ℝ) (m n : ℕ) (x y : V) :
    steps T (m+n) x y = ∑ z, steps T m x z * steps T n z y := by
  induction m generalizing x with
  | zero => simp [steps]
  | succ m ih =>
    rw [Nat.succ_add,steps]
    simp_rw [ih]
    simp only [steps,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]

theorem act_add (T : V → V → ℝ) (m n : ℕ) (f : V → ℝ) :
    act (steps T (m+n)) f = act (steps T m) (act (steps T n) f) := by
  funext x
  simp only [act,steps_add T m n,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end LinearArboricity.Diffusion
