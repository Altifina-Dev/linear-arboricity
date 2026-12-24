import LinearArboricity.Solve
import LinearArboricity.Flexible

/-! Exact fractional degrees. The same number z x is subtracted at each
flexible end at x. There is no subtraction at the other end of a stub. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {F H : SimpleGraph V} {h z d u : V → ℝ}
    {α : ℝ} {m n : ℕ}

noncomputable def normalized (d h u : V → ℝ) (α : ℝ) (x : V) :=
  (u x + α*h x - α*d x) / h x

structure Correct (F : SimpleGraph V) (d h u : V → ℝ) (α : ℝ) (z : V → ℝ) : Prop where
  stub : ∀ x, α - z x ∈ Set.Icc (0:ℝ) 1
  edge : ∀ x y, α - z x - z y ∈ Set.Icc (0:ℝ) 1
  total : ∀ x, u x + (h x - F.degree x) * (α-z x) +
    (∑ y ∈ F.neighborFinset x, (α-z x-z y)) = α * d x

theorem Flexible.correct (a : Flexible F h) (hl : 1/4 ≤ α) (hu : α ≤ 3/4)
    (hz : ∀ x, |z x| ≤ 1/8)
    (he : ∀ x, z x + act (walk F h) z x = normalized d h u α x) :
    Correct F d h u α z := by
  refine ⟨?_,?_,?_⟩
  · intro x
    constructor <;> linarith [(abs_le.mp (hz x)).1,(abs_le.mp (hz x)).2]
  · intro x y
    constructor <;> linarith [abs_le.mp (hz x),abs_le.mp (hz y)]
  · intro x
    have hh := he x
    have hp := a.pos x
    rw [walk_apply,normalized] at hh
    field_simp at hh
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree]
    linarith only [hh]

theorem Flexible.assign (c : Flexible F h) (hl : 1/4 ≤ α) (hu : α ≤ 3/4)
    {A e b : ℝ} (ha : 0 ≤ A) (he : 0 ≤ e) (hb : 0 ≤ b) (hb' : b < 1)
    (h0 : ∀ x, |normalized d h u α x| ≤ A)
    (hf : ∀ x, |act (steps (walk F h) n) (normalized d h u α) x| ≤ e)
    (hr : ∀ x, ∑ y, steps (walk F h) m x y ≤ b)
    (hs : n*A + m*e/(1-b) ≤ 1/8) : ∃ z, Correct F d h u α z := by
  obtain ⟨z,hz,hz'⟩ := c.chain.solve h0 ha hf he hb hb' hr
  exact ⟨z,c.correct hl hu (fun x => (hz x).trans hs) hz'⟩

end LinearArboricity.Diffusion
