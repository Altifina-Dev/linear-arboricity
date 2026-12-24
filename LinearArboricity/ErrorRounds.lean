import LinearArboricity.Diffusion

/-! The exact residual after finitely many rounds. Each round subtracts
the current normalized error from every flexible end of the copy. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

noncomputable def error (T : V → V → ℝ) (f : V → ℝ) (n : ℕ) (x : V) :=
  (-1 : ℝ)^n * act (steps T n) f x

noncomputable def correction (T : V → V → ℝ) (f : V → ℝ) (n : ℕ) (x : V) :=
  ∑ i ∈ range n, error T f i x

theorem error_abs (T : V → V → ℝ) (f : V → ℝ) (n : ℕ) (x : V) :
    |error T f n x| = |act (steps T n) f x| := by
  simp [error,abs_mul]

theorem error_next (T : V → V → ℝ) (f : V → ℝ) (n : ℕ) (x : V) :
    error T f (n+1) x = -act T (error T f n) x := by
  unfold error
  rw [steps_act,pow_succ']
  simp only [act,mul_sum,neg_mul,one_mul,← sum_neg_distrib]
  simp [mul_left_comm]

theorem residual (T : V → V → ℝ) (f : V → ℝ) (n : ℕ) (x : V) :
    correction T f n x + act T (correction T f n) x = f x - error T f n x := by
  induction n with
  | zero => simp [correction,error,act_zero]; simp [act,correction]
  | succ n ih =>
    have he (y) : correction T f (n+1) y = correction T f n y + error T f n y :=
      sum_range_succ _ _
    rw [error_next]
    simp only [act,he,mul_add,sum_add_distrib] at ih ⊢
    linarith

end LinearArboricity.Diffusion
