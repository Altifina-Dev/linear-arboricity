import LinearArboricity.CutChoice

/-! Keeping the collected arcs in the graph throughout the second
rounding. The integer part of each collected total is fixed in advance.
Its remaining arc has value in [0,1). -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

open Signs

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ}

noncomputable def augmented (s t : E → V) (f : E → ℝ) : E ⊕ V → ℝ :=
  Sum.elim f (fun v => Int.fract (net s t f v))

omit [Fintype V] in
theorem augmented_range (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1) (s t : E → V)
    (e : E ⊕ V) : 0 ≤ augmented s t f e ∧ augmented s t f e ≤ 1 := by
  cases e with
  | inl e => exact hf e
  | inr v => exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

omit [Fintype W] in
theorem augmented_integer (hi : ∀ x, ∃ z : ℤ, net (u ∘ s) (u ∘ t) f x = z)
    (y : V ⊕ W) :
    ∃ z : ℤ, net (Sum.map s u) (sink t W) (augmented s t f) y = z := by
  cases y with
  | inl v =>
    rw [net_bin]
    exact ⟨⌊net s t f v⌋, by
      change net s t f v - Int.fract (net s t f v) = _
      rw [Int.fract,sub_sub_cancel]⟩
  | inr x =>
    obtain ⟨z,hz⟩ := hi x
    obtain ⟨b,hb⟩ := tally_int u (fun v => ⌊net s t f v⌋) x
    refine ⟨z-b,?_⟩
    rw [net_all,Int.cast_sub,← hz,← hb,net_comp]
    unfold tally
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    by_cases h : u v = x
    · simp only [if_pos h]
      rfl
    · simp [h]

omit [Fintype W] in
theorem recover {F : E ⊕ V → ℝ}
    (h : ∀ v, net (Sum.map s u) (sink t W) F (.inl v) =
      net (Sum.map s u) (sink t W) (augmented s t f) (.inl v)) (v : V) :
    net s t (fun e => F (.inl e)) v - net s t f v =
      F (.inr v) - Int.fract (net s t f v) := by
  have hh := h v
  rw [net_bin,net_bin] at hh
  simp only [augmented,Sum.elim_inl,Sum.elim_inr] at hh
  linarith

end LinearArboricity.Balance
