import LinearArboricity.NestedHub
import LinearArboricity.IntegralLevel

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

abbrev Axis (E V W : Type u) := Signed ((E ⊕ V) ⊕ (V ⊕ W))

theorem nested_level (p : W → I) (hp : ∀ e, p (u (s e)) = p (u (t e)))
    (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1) (hub : V → Option J) (hm : 0 < m)
    (A : Finset E) (ha : ∀ e ∈ A, f e = 1/2) :
    ∃ (name : E → Axis E V W) (flip : E → Bool),
      Influence (ends s t) A hub m name ∧ Separate A name (p ∘ u ∘ s) ∧
      ∀ x : Axis E V W → Bool, ∃ (z : E → ℤ) (B : V → ℝ),
        TwoLevels s t u f hub B z ∧ (∀ e ∈ A, z e = 1 ↔ x (name e) = flip e) ∧
        (∀ v, 0 ≤ B v) ∧ (∀ v, ∃ i : ℤ, B v = i) ∧
        ∀ j, ∀ T : Finset E, (∀ e b, hub (ends s t e b) = some j → e ∈ T) →
        ∀ U : Finset V, (∀ v, hub v = some j ↔ v ∈ U) →
          ∑ v ∈ U, B v ≤ (⌈((T.card : ℝ) + 2*U.card) / m⌉₊ : ℝ) := by
  let q : V ⊕ W → I := Sum.elim (p ∘ u) p
  let i : E ↪ E ⊕ V := ⟨Sum.inl,Sum.inl_injective⟩
  have hi (e : E ⊕ V) : q (Sum.map s u e) = q (sink t W e) := by
    cases e with
    | inl e => exact hp e
    | inr v => rfl
  have hh (e) (he : e ∈ A) : i e ∈ A.map i := mem_map_of_mem i he
  have hx (e) (he : e ∈ A.map i) : augmented s t f e = 1/2 := by
    obtain ⟨y,hy,rfl⟩ := mem_map.mp he
    exact ha y hy
  obtain ⟨n,b,h,hs,hmx⟩ := integral_level q id (u := q) (fun _ => rfl) hi
    (augmented_range hf s t)
    (fun x => ⟨0,by rw [Int.cast_zero]; exact net_self _ _ _ hi x⟩)
    (stageHub W hub) hm _ hx
  have he (e : E) (d : Bool) : endpoints s t u (.inl e) d = .inl (ends s t e d) := by
    cases d <;> rfl
  have hc : Influence (ends s t) A hub m (n ∘ i) :=
    h.pull i Sum.inl hh (fun e _ => he e) (by intros; rfl)
  refine ⟨_,b ∘ i,hc,fun e he f hf => hs _ (hh e he) _ (hh f hf),fun x => ?_⟩
  obtain ⟨z,B,hz,hf',hb,hi',hu⟩ := hmx x
  refine ⟨_,_,lower_mixed hz,fun e he => hf' _ (hh e he),?_,?_,?_⟩
  · intro v
    split
    · exact hb _
    · exact le_rfl
  · intro v
    split
    · exact hi' _
    · exact ⟨0,Int.cast_zero.symm⟩
  · intro j T ht U hv
    let D := U.image (Sum.inl : V → V ⊕ W)
    have hd (v : V ⊕ W) : stageHub W hub v = some j ↔ v ∈ D := by
      cases v with
      | inl v => simpa [D,stageHub] using hv v
      | inr w => simp [D,stageHub]
    have ha' (a : E ⊕ V) (d) (ha : stageHub W hub (endpoints s t u a d) = some j) :
        a ∈ T.disjSum U := by
      cases a with
      | inl e =>
        rw [he e d] at ha
        exact inl_mem_disjSum.mpr (ht _ _ ha)
      | inr v =>
        cases d
        · contradiction
        · exact inr_mem_disjSum.mpr ((hv v).mp ha)
    have hb' := hu j _ ha' D hd
    unfold D at hb'
    rw [card_disjSum,card_image_of_injective _ Sum.inl_injective,Nat.cast_add,
      add_assoc,← two_mul,sum_image Sum.inl_injective.injOn] at hb'
    refine le_trans (sum_le_sum ?_) hb'
    intro v hV
    simp [(hv v).mpr hV]

end LinearArboricity.Balance
