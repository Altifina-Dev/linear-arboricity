import LinearArboricity.Independent
import LinearArboricity.MergeLeaves

/-! The sign lemma for a component. An open component can be treated
using the merged free vertex, at which there is no constraint. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v} {g : Ends E V} {c : Ends E Bool}
    {S : Finset E} {x : V} {P : V → Prop}

theorem factor_cases (c : Ends E Bool) (S : Finset E) :
    (∏ e ∈ S, factor c e) = 1 ∨ (∏ e ∈ S, factor c e) = -1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [prod_insert he]
    have hh : factor c e = 1 ∨ factor c e = -1 := by
      unfold factor
      cases c e false <;> cases c e true <;> decide
    rcases hh with hh | hh <;> rcases ih with ih | ih <;> simp [hh, ih]

theorem even_signs (hc : ConnectedAt g S x) (he : EvenAt g S) (c : Ends E Bool) :
    ∃ p cs, Plan g c S x p cs ∧
      ∀ (b : Bool) (u : List (Signed E) → Bool), ∃ f : E → Bool,
        (∀ a ∈ flip b p ++ applyFlips u cs, f a.1.1 = a.2) ∧
        ∀ y, ∑ e ∈ S, contribution g c y e (f e) =
          if x = y ∧ (∏ e ∈ S, factor c e) ≠ 1 then 2 * value b else 0 := by
  obtain ⟨p,cs,h⟩ := signs hc he c
  refine ⟨p,cs,h,fun b u => ?_⟩
  obtain ⟨f,hf,hs⟩ := h.independent b u
  refine ⟨f,hf,fun y => ?_⟩
  rw [hs]
  rcases factor_cases c S with hh | hh
  · simp [hh]
  · have hn : (-1 : ℤ) ≠ 1 := by decide
    by_cases he : x = y <;> simp [he,hh,hn]
    ring

theorem free_signs [Fintype V] (hc : ConnectedAt g S x) (hx : P x)
    (he : ∀ y, ¬P y → ∃ k, degree g S y = 2 * k) (c : Ends E Bool) :
    ∃ p cs, Plan (merge P x g) c S x p cs ∧
      ∀ (b : Bool) (u : List (Signed E) → Bool), ∃ f : E → Bool,
        (∀ a ∈ flip b p ++ applyFlips u cs, f a.1.1 = a.2) ∧
        ∀ y, ¬P y → ∑ e ∈ S, contribution g c y e (f e) = 0 := by
  obtain ⟨p,cs,h⟩ := signs (merge_connected (P := P) hc) (merge_even hx he) c
  refine ⟨p,cs,h,fun b u => ?_⟩
  obtain ⟨f,hf,hs⟩ := h.independent b u
  refine ⟨f,hf,fun y hy => ?_⟩
  have hn : x ≠ y := fun he => hy (he ▸ hx)
  simpa only [if_neg hn,merge_contribution (c := c) (g := g) hx hy] using hs y

end LinearArboricity.Signs
