import LinearArboricity.Augmented

/-! Rounding the extra arc of a bin controls the bin. Its change also
records exactly the change made at the parent vertex. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

open Signs

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ}

variable {F : E ⊕ V → ℝ}

omit [Fintype W] in
theorem recover_parent
    (h : ∀ v, net (Sum.map s u) (sink t W) F (.inl v) =
      net (Sum.map s u) (sink t W) (augmented s t f) (.inl v)) (x : W) :
    net (u ∘ s) (u ∘ t) (fun e => F (.inl e)) x - net (u ∘ s) (u ∘ t) f x =
      net (Sum.map s u) (sink t W) F (.inr x) -
        net (Sum.map s u) (sink t W) (augmented s t f) (.inr x) := by
  rw [net_comp,net_comp,net_all,net_all]
  unfold tally
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hu : u v = x
  · simp only [if_pos hu]
    exact recover h v
  · simp [hu]

omit [Fintype V] [Fintype W] in
theorem bit_close {S T : E → V} {U : V → W} {g : E → ℤ}
    (a : Split S T U f 2 g) (b : E → Bool) (e : E)
    (hf : 0 ≤ f e ∧ f e < 1) : |(bit g b e : ℝ) - f e| < 1 := by
  obtain ⟨hl,hu⟩ := hf
  by_cases h : f e = 0
  · have hh := a.fixed e 0 (by rw [h]; simp)
    simp [bit,h,hh]
  have hp := lt_of_le_of_ne hl (Ne.symm h)
  rcases bit_cases g b e with hh | hh
  · rw [hh,Int.cast_zero,abs_lt]
    constructor <;> linarith
  · rw [hh,Int.cast_one,abs_lt]
    constructor <;> linarith

end LinearArboricity.Balance
