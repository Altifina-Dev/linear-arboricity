import LinearArboricity.Recover

/-! Any cuts away from inserted vertices preserve all collected totals
to within one. Integral assignments are fixed throughout the rounding. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

open Signs

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ}

structure Rounded (s t : E → V) (u : V → W) (f : E → ℝ)
    (B : W → ℝ) (z : E → ℤ) : Prop where
  binary : ∀ e, z e = 0 ∨ z e = 1
  fixed : ∀ e, f e = 0 ∨ f e = 1 → (z e : ℝ) = f e
  bin : ∀ v, |net s t (fun e => (z e : ℝ)) v - net s t f v| < 1
  vertex : ∀ x, |net (u ∘ s) (u ∘ t) (fun e => (z e : ℝ)) x -
    net (u ∘ s) (u ∘ t) f x| ≤ B x

omit [Fintype W] in
theorem project_bits {g : E ⊕ V → ℤ} {B : V ⊕ W → ℝ}
    (a : Split (Sum.map s u) (sink t W) id (augmented s t f) 2 g)
    (b : E ⊕ V → Bool)
    (h : ∀ y, |net (Sum.map s u) (sink t W) (fun e => (bit g b e : ℝ)) y -
      net (Sum.map s u) (sink t W) (augmented s t f) y| ≤ B y)
    (hb : ∀ v, B (.inl v) = 0) :
    Rounded s t u f (fun x => B (.inr x)) (fun e => bit g b (.inl e)) := by
  have hh (v) : net (Sum.map s u) (sink t W) (fun e => (bit g b e : ℝ)) (.inl v) =
      net (Sum.map s u) (sink t W) (augmented s t f) (.inl v) := by
    have hc := h (.inl v)
    rw [hb] at hc
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hc)
  refine ⟨fun _ => bit_cases _ _ _,?_,?_,?_⟩
  · intro e he
    rcases he with he | he
    · have h0 := a.fixed (.inl e) 0 (by simp [augmented,he])
      simp [bit,h0,he]
    · have h1 := a.fixed (.inl e) 2 (by simp [augmented,he])
      simp [bit,h1,he]
  · intro v
    rw [recover hh v]
    exact bit_close a b (.inr v) ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  · intro x
    rw [recover_parent hh x]
    exact h (.inr x)

end LinearArboricity.Balance
