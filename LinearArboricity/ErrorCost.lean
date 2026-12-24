import LinearArboricity.WalkMass
import LinearArboricity.ErrorRounds

/-! Block estimates for the successive corrections. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

variable {h f : V → ℝ} {e : ℝ}

theorem Chain.tail (c : Chain T h) (hf : ∀ x, |act (steps T n) f x| ≤ e)
    (he : 0 ≤ e) (hb : 0 ≤ b) (hr : ∀ x, ∑ y, steps T m x y ≤ b)
    (k i : ℕ) (x : V) : |error T f (n+k*m+i) x| ≤ b^k * e := by
  rw [error_abs,Nat.add_comm _ i,Nat.add_comm n,act_add,act_add]
  exact c.max (c.loss hf he hb hr k) (by positivity) i x

theorem Chain.cost (c : Chain T h) (h0 : ∀ x, |f x| ≤ a) (ha : 0 ≤ a)
    (hf : ∀ x, |act (steps T n) f x| ≤ e) (he : 0 ≤ e)
    (hb : 0 ≤ b) (hb' : b < 1) (hr : ∀ x, ∑ y, steps T m x y ≤ b)
    (k : ℕ) (x : V) :
    |correction T f (n+k*m) x| ≤ (n:ℝ)*a + m*e/(1-b) * (1-b^k) := by
  induction k with
  | zero =>
    simp only [zero_mul,add_zero,pow_zero,sub_self,mul_zero]
    apply le_trans (abs_sum_le_sum_abs _ _)
    have hh (i) (_ : i ∈ range n) : |error T f i x| ≤ a := by
      rw [error_abs]
      exact c.max h0 ha i x
    simpa using sum_le_sum hh
  | succ k ih =>
    have hh : |∑ i ∈ range m, error T f (n+k*m+i) x| ≤ m * (b^k*e) := by
      apply le_trans (abs_sum_le_sum_abs _ _)
      simpa using sum_le_sum (s := range m) (fun i _ => c.tail hf he hb hr k i x)
    unfold correction
    rw [Nat.succ_mul,← Nat.add_assoc,sum_range_add]
    apply le_trans (abs_add_le _ _) ((add_le_add ih hh).trans _)
    apply le_of_eq
    rw [pow_succ]
    have hn := sub_pos.mpr hb'
    field_simp
    ring

end LinearArboricity.Diffusion
