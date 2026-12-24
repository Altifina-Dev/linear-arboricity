import LinearArboricity.Diffusion

/-! Local energy inequality. A weight w(x,y) and its reciprocal on the
reverse step allow a direct Cauchy–Schwarz proof of the spreading bound. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

variable {h : V → ℝ} {w : V → V → ℝ} {U : Finset V}

structure Region (T : V → V → ℝ) (U : Finset V) (w : V → V → ℝ) (a : ℝ) : Prop where
  positive : ∀ x ∈ U, ∀ y ∈ U, 0 < w x y
  inverse : ∀ x ∈ U, ∀ y ∈ U, T x y ≠ 0 → w x y * w y x = 1
  small : ∀ x ∈ U, ∑ y ∈ U, T x y * w x y ≤ a

structure Chain (T : V → V → ℝ) (h : V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ T x y
  mass : ∀ x, ∑ y, T x y ≤ 1
  pos : ∀ x, 0 < h x
  balance : ∀ x y, h x * T x y = h y * T y x

theorem Region.row (r : Region T U w a) (c : Chain T h) (f : V → ℝ) {x : V} (hx : x ∈ U) :
    h x * (∑ y ∈ U, T x y * f y)^2 ≤
      a * ∑ y ∈ U, h y * (f y)^2 * (T y x * w y x) := by
  let g y := T x y * w x y
  let k y := T x y * w y x * (f y)^2
  have hg (y) (hy : y ∈ U) : 0 ≤ g y :=
    mul_nonneg (c.nonneg _ _) (r.positive _ hx _ hy).le
  have hk (y) (hy : y ∈ U) : 0 ≤ k y :=
    mul_nonneg (mul_nonneg (c.nonneg _ _) (r.positive _ hy _ hx).le) (sq_nonneg _)
  have he (y) (hy : y ∈ U) : (T x y * f y)^2 = g y * k y := by
    unfold g k
    by_cases hz : T x y = 0
    · simp [hz]
    calc
      _ = T x y ^ 2 * (w x y * w y x) * f y ^ 2 := by rw [r.inverse x hx y hy hz,mul_one,mul_pow]
      _ = _ := by ring
  have hh := sum_sq_le_sum_mul_sum_of_sq_eq_mul U hg hk he
  apply le_trans (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_right (r.small x hx) (sum_nonneg hk))) (c.pos x).le)
  rw [mul_left_comm,mul_sum]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro y _
  unfold k
  rw [← mul_assoc,← mul_assoc,c.balance]
  ring

end LinearArboricity.Diffusion
