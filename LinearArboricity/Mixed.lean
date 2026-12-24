import LinearArboricity.RoundingStage

/-! Hubs can be kept as single bins. The auxiliary arc at such a bin
is unused when its prescribed net is integral. Marks at these bins
therefore charge only the corresponding hubs. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

open Signs

universe u v w z

variable {E : Type u} {V : Type v} {W : Type w} {J : Type z}
    [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ} {hub : V → Option J}

structure Mixed (s t : E → V) (u : V → W) (f : E → ℝ) (hub : V → Option J)
    (B : V → ℝ) (r : E → ℤ) : Prop where
  binary : ∀ e, r e = 0 ∨ r e = 1
  fixed : ∀ e, f e = 0 ∨ f e = 1 → (r e : ℝ) = f e
  bin : ∀ v, hub v = none → |net s t (fun e => (r e : ℝ)) v - net s t f v| < 1
  exact : ∀ x, (∀ v, u v = x → hub v = none) →
    net (u ∘ s) (u ∘ t) (fun e => (r e : ℝ)) x = net (u ∘ s) (u ∘ t) f x
  charge : ∀ v, (∃ i : ℤ, net s t f v = i) →
    |net s t (fun e => (r e : ℝ)) v - net s t f v| ≤ B v

omit [Fintype W] in
theorem mixed_bits {g : E ⊕ V → ℤ} {B : V → ℝ}
    (a : Split (Sum.map s u) (sink t W) id (augmented s t f) 2 g)
    (b : E ⊕ V → Bool)
    (h : ∀ y, |net (Sum.map s u) (sink t W) (fun e => (bit g b e : ℝ)) y -
      net (Sum.map s u) (sink t W) (augmented s t f) y| ≤
        Sum.elim B (fun _ => 0) y)
    (hb : ∀ v, hub v = none → B v = 0) :
    Mixed s t u f hub B (fun e => bit g b (.inl e)) := by
  let F := fun e => (bit g b e : ℝ)
  have he (v : V) :
      |(net s t (fun e => F (.inl e)) v - net s t f v) -
        (F (.inr v) - Int.fract (net s t f v))| ≤ B v := by
    have hh := h (.inl v)
    rw [net_bin,net_bin] at hh
    simp only [augmented,Sum.elim_inl,Sum.elim_inr] at hh
    unfold F
    rwa [sub_sub_sub_comm]
  have hx (v : V) (hv : hub v = none) :
      net s t (fun e => F (.inl e)) v - net s t f v =
        F (.inr v) - Int.fract (net s t f v) := by
    have hh := he v
    rw [hb v hv] at hh
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  refine ⟨fun _ => bit_cases _ _ _,?_,?_,?_,?_⟩
  · intro e hh
    rcases hh with hh | hh
    · have h0 := a.fixed (.inl e) 0 (by simp [augmented,hh])
      simp [bit,h0,hh]
    · have h1 := a.fixed (.inl e) 2 (by simp [augmented,hh])
      simp [bit,h1,hh]
  · intro v hv
    rw [hx v hv]
    exact bit_close a b (.inr v) ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  · intro x hg
    apply sub_eq_zero.mp
    have hh := h (.inr x)
    rw [net_all,net_all,Sum.elim_inr,abs_nonpos_iff] at hh
    refine Eq.trans ?_ hh
    rw [net_comp,net_comp]
    unfold tally
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    by_cases hu : u v = x
    · simp only [if_pos hu]
      exact hx v (hg v hu)
    · simp [hu]
  · rintro v ⟨i,hi⟩
    have hh : augmented s t f (.inr v) = 0 := by simp [augmented,hi]
    have h0 := a.fixed (.inr v) 0 (by rw [hh]; simp)
    have hz : F (.inr v) = 0 := by simp [F,bit,h0]
    have ht := he v
    rw [hz,hi,Int.fract_intCast,sub_zero,sub_zero] at ht
    rw [hi]
    exact ht

end LinearArboricity.Balance
