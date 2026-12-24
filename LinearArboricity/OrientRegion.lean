import LinearArboricity.Spread

/-! Any orientation with small outgoing transition mass supplies
reciprocal weights on the region. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

variable {h : V → ℝ} {w : V → V → ℝ} {X Y U : Finset V}

noncomputable def factor (R : V → V → Prop) (a : ℝ) (x y : V) :=
  if R x y then 1/a else a

theorem orient (c : Chain T h) (ha : 0 < a) (R : V → V → Prop)
    (hr : ∀ x ∈ U, ∀ y ∈ U, T x y ≠ 0 → (R x y ↔ ¬ R y x))
    (hf : ∀ x ∈ U, ∑ y ∈ U with R x y, T x y ≤ a^2) :
    Region T U (factor R a) (2*a) := by
  refine ⟨by intros; unfold factor; split <;> positivity,?_,?_⟩
  · intro x hx y hy hn
    by_cases h : R y x <;> simp [factor,hr x hx y hy hn,h,ha.ne']
  · intro x hx
    have hh := le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun y _ _ => c.nonneg x y)) (c.mass x)
    calc
      _ ≤ ∑ y ∈ U, ((if R x y then T x y else 0) * (1/a) + T x y * a) := by
        apply sum_le_sum
        intro y _
        have := c.nonneg x y
        unfold factor
        split <;> simp [mul_nonneg this ha.le]
      _ ≤ a^2 * (1/a) + 1 * a := by
        rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_filter]
        exact add_le_add (mul_le_mul_of_nonneg_right (hf x hx) (by positivity))
          (mul_le_mul_of_nonneg_right hh ha.le)
      _ = _ := by field_simp; ring

end LinearArboricity.Diffusion
