import LinearArboricity.CloseBins

/-! Rounding both a bin and the collection to which it belongs. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ}

structure Nested (s t : E → V) (u : V → W) (f : E → ℝ) (g : E → ℤ) : Prop where
  edge : ∀ e, g e = ⌊f e⌋ ∨ g e = ⌈f e⌉
  bin : ∀ x, |net s t (fun e => (g e : ℝ)) x - net s t f x| < 1
  total : ∀ y, |net (u ∘ s) (u ∘ t) (fun e => (g e : ℝ)) y -
    net (u ∘ s) (u ∘ t) f y| < 1

theorem near_int {x : ℝ} {a : ℤ} (h : a = ⌊x⌋ ∨ a = ⌈x⌉) :
    |(a : ℝ) - x| < 1 := by
  rw [abs_lt]
  rcases h with rfl|rfl
  · constructor <;> linarith only [Int.floor_le x,Int.lt_floor_add_one x]
  · constructor <;> linarith only [Int.le_ceil x,Int.ceil_lt_add_one x]

theorem nested (s t : E → V) (u : V → W) (f : E → ℝ) :
    ∃ g, Nested s t u f g := by
  let F : E ⊕ W → ℝ := Sum.elim f (fun w => -net (u ∘ s) (u ∘ t) f w)
  obtain ⟨g,b,hg,hb,he,hu⟩ := collected (beginAt s W) (extra t W) (collapse u) F
    (fun x => ⟨0,by rw [Int.cast_zero]; exact net_closed s t u f x⟩)
  refine ⟨fun e => g (.inl e),fun e => hg (.inl e),?_,?_⟩
  · intro x
    have hh := near_int (hb (.inl (.inl x)))
    rw [← he,net_inside,net_inside] at hh
    exact hh
  · intro y
    have hh := near_int (hb (.inl (.inr y)))
    rw [← he,net_outside,net_outside] at hh
    have ht := hu (some y)
    rw [show net (collapse u ∘ beginAt s W) (collapse u ∘ extra t W) F (some y) = 0
      from net_closed s t u f (some y),net_point] at ht
    have hv := eq_neg_of_add_eq_zero_left ht
    rw [hv]
    change |(g (.inr y) : ℝ) - -net (u ∘ s) (u ∘ t) f y| < 1 at hh
    rw [abs_lt] at hh ⊢
    constructor <;> linarith only [hh.1,hh.2]

end LinearArboricity.Balance
