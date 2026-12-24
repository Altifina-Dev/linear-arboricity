import LinearArboricity.DirectDecision

/-! A directed level, with the influence and total cost of its marks. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

open Signs Fragments

universe u v w z

variable {E : Type u} {V : Type v} {W : Type w} {J : Type z}
    [Fintype E] [Fintype V] [Fintype W] [Fintype J]
    {s t : E → V} {u : V → W} {f : E → ℝ} {hub : V → Option J} {m : ℕ}

theorem integral_level {I : Type*} (p : V → I) (q : W → I)
    (hp : ∀ v, p v = q (u v)) (ht : ∀ e, p (s e) = p (t e))
   (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1)
    (hi : ∀ x, ∃ z : ℤ, net (u ∘ s) (u ∘ t) f x = z)
    (hub : V → Option J) (hm : 0 < m) (A : Finset E) (ha : ∀ e ∈ A, f e = 1/2) :
    ∃ (name : E → Signed (E ⊕ V)) (flip : E → Bool),
      Influence (ends s t) A hub m name ∧ Separate A name (p ∘ s) ∧
      ∀ x : Signed (E ⊕ V) → Bool, ∃ (z : E → ℤ) (B : V → ℝ),
        Mixed s t u f hub B z ∧ (∀ e ∈ A, z e = 1 ↔ x (name e) = flip e) ∧
        (∀ v, 0 ≤ B v) ∧ (∀ v, ∃ i : ℤ, B v = i) ∧
        ∀ j, ∀ T : Finset E, (∀ e b, hub (ends s t e b) = some j → e ∈ T) →
        ∀ U : Finset V, (∀ v, hub v = some j ↔ v ∈ U) →
          ∑ v ∈ U, B v ≤ (⌈((T.card : ℝ) + U.card) / m⌉₊ : ℝ) := by
  obtain ⟨S,L,C,n,b,hs,h,hmx⟩ := round_level hf hi hub hm
  let i : E ↪ E ⊕ V := ⟨Sum.inl,Sum.inl_injective⟩
  have he (e : E) (d : Bool) : endpoints s t u (.inl e) d = .inl (ends s t e d) := by
    cases d <;> rfl
  have hh : Influence (ends s t) A hub m (n ∘ i) :=
    h.control.pull i Sum.inl (fun e he => hs e (ha e he)) (fun e _ => he e) (by intros; rfl)
  have hs' : Separate A (n ∘ i) (p ∘ s) := by
    have hc : ∀ a ∈ S, Sum.elim p q (endpoints s t u a false) =
        Sum.elim p q (endpoints s t u a true) := by
      rintro (e|v) _
      · exact ht e
      · exact (hp v).symm
    intro e he f hf h'
    exact h.group_id _ hc _ (hs _ (ha _ he)) _ (hs _ (ha _ hf)) h'
  refine ⟨_,b ∘ i,hh,hs',fun x => ?_⟩
  obtain ⟨z,hz,hf'⟩ := hmx x
  refine ⟨_,_,hz,fun e he => hf' e (ha e he),fun v =>
    Int.cast_nonneg.mpr (charges_nonneg _ _ _ _ _),fun v => ⟨_,rfl⟩,?_⟩
  intro j T ht U hu
  have hc : ∀ a ∈ S, ∀ d, stageHub W hub (endpoints s t u a d) = some j →
      a ∈ T.disjSum U := by
    rintro (e|v) _ d hd
    · rw [he e d] at hd
      exact inl_mem_disjSum.mpr (ht _ _ hd)
    · apply inr_mem_disjSum.mpr
      cases d
      · contradiction
      · exact (hu v).mp hd
  have huu : ∀ y ∈ U.image (Sum.inl : V → V ⊕ W), stageHub W hub y = some j := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (hu v).mpr hv
  have ht' := charges_sum h.cuts h.pieces j _ hc _ huu x
  rw [card_disjSum,Nat.cast_add,sum_image (Sum.inl_injective.injOn)] at ht'
  unfold paid
  exact_mod_cast ht'

end LinearArboricity.Balance
