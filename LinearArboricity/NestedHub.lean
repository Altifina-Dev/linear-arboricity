import LinearArboricity.DirectDecision
import LinearArboricity.NestedSplit

/-! Add the fractional part of the net as an incoming arc at each
inner bin, from its outer bin. The aggregate for the whole group
has net zero identically. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

open Signs Fragments

universe u

variable {E V W J I : Type u} [Fintype I]
    [Fintype E] [Fintype V] [Fintype W] [Fintype J]
    {s t : E → V} {u : V → W} {f : E → ℝ} {hub : V → Option J} {m : ℕ}

omit [Fintype V] in
theorem net_self (s t : E → V) (f : E → ℝ) (h : ∀ e, s e = t e) (x : V) :
    net s t f x = 0 := by
  simp [net,funext h]

structure TwoLevels (s t : E → V) (u : V → W) (f : E → ℝ) (hub : V → Option J)
    (B : V → ℝ) (r : E → ℤ) : Prop where
  binary : ∀ e, r e = 0 ∨ r e = 1
  fixed : ∀ e, f e = 0 ∨ f e = 1 → (r e : ℝ) = f e
  bin : ∀ v, |net s t (fun e => (r e : ℝ)) v - net s t f v| < 1 + B v
  exact : ∀ v, hub v = none → B v = 0
  total : ∀ x, (∀ v, u v = x → hub v = none) →
    |net (u ∘ s) (u ∘ t) (fun e => (r e : ℝ)) x - net (u ∘ s) (u ∘ t) f x| < 1

omit [Fintype W] [Fintype J] [Fintype I] in
theorem lower_mixed {p : V ⊕ W → I} {B : V ⊕ W → ℝ} {r : E ⊕ V → ℤ}
    (h : Mixed (Sum.map s u) (sink t W) p (augmented s t f) (stageHub W hub) B r) :
    TwoLevels s t u f hub (fun v => if (hub v).isSome then B (.inl v) else 0)
      (fun e => r (.inl e)) := by
  let F := fun e => (r e : ℝ)
  let A := augmented s t f
  let D v := net s t (fun e => F (.inl e)) v - net s t f v
  let Z (v : V) := F (.inr v) - A (.inr v)
  have he (v) : net (Sum.map s u) (sink t W) A (.inl v) = (⌊net s t f v⌋ : ℝ) := by
    rw [net_bin]
    change net s t f v - Int.fract (net s t f v) = _
    rw [Int.fract,sub_sub_cancel]
  have hw (v) (hv : hub v = none) : D v = Z v := by
    have hh := h.bin (.inl v) hv
    have ht : net (Sum.map s u) (sink t W) A (.inl v) = (⌊net s t f v⌋ : ℝ) := he v
    obtain ⟨a,ha⟩ := net_int (Sum.map s u) (sink t W) r (.inl v)
    change |net (Sum.map s u) (sink t W) F (.inl v) -
      net (Sum.map s u) (sink t W) A (.inl v)| < 1 at hh
    rw [ha,ht,abs_lt] at hh
    have hi : -1 < a - ⌊net s t f v⌋ ∧ a - ⌊net s t f v⌋ < 1 := by exact_mod_cast hh
    have hz : net (Sum.map s u) (sink t W) F (.inl v) =
        net (Sum.map s u) (sink t W) A (.inl v) := by
      exact ha.trans ((congrArg (fun z : ℤ => (z:ℝ))
        (show a = ⌊net s t f v⌋ by omega)).trans ht.symm)
    rw [net_bin,net_bin] at hz
    have hz' : net s t (fun e => F (.inl e)) v - F (.inr v) =
        net s t f v - A (.inr v) := hz
    unfold D Z
    linarith only [hz']
  have hr (v) : |Z v| < 1 := by
    have hh : 0 ≤ A (.inr v) ∧ A (.inr v) < 1 :=
      ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    change |(r (.inr v) : ℝ) - A (.inr v)| < 1
    by_cases hz : A (.inr v) = 0
    · have h' : (r (.inr v) : ℝ) = A (.inr v) := h.fixed _ (Or.inl hz)
      rw [h',sub_self,abs_zero]
      exact zero_lt_one
    · rw [abs_lt]
      have hp := lt_of_le_of_ne hh.1 (Ne.symm hz)
      rcases h.binary (.inr v) with h'|h' <;> rw [h'] <;> push_cast <;>
        constructor <;> linarith
  refine ⟨fun e => h.binary (.inl e),fun e => h.fixed (.inl e),?_,?_,?_⟩
  · intro v
    change |D v| < _
    cases hv : hub v with
    | none => simpa [hv,hw v hv] using hr v
    | some j =>
      have hh := h.charge (.inl v) ⟨_,he v⟩
      rw [net_bin,net_bin,sub_sub_sub_comm] at hh
      change |D v - Z v| ≤ B (.inl v) at hh
      change |D v| < 1+B (.inl v)
      rw [abs_lt]
      obtain ⟨hl,hu⟩ := abs_le.mp hh
      obtain ⟨hl',hu'⟩ := abs_lt.mp (hr v)
      constructor <;> linarith
  · intro v hv; simp [hv]
  · intro x hx
    have hh := h.bin (.inr x) rfl
    rw [net_all,net_all] at hh
    refine lt_of_eq_of_lt (congrArg abs ?_) hh
    rw [net_comp,net_comp]
    unfold tally
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    by_cases hv : u v = x
    · simp only [if_pos hv]
      exact hw v (hx v hv)
    · simp [hv]

end LinearArboricity.Balance
