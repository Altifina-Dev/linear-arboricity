import LinearArboricity.WaitingCircuitOrient

/-! Strip short balanced connected even edge sets outside the forest.
Each removed piece admits independent reversal with zero net contribution. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r : ℕ}

inductive Strips (g : Ends E V) (c : Ends E Bool) (r : ℕ) :
    Finset E → Finset E → Prop where
  | stop (S) : Strips g c r S S
  | take {S R X} (sub : X ⊆ S) (size : X.card ≤ 2*r) (even : EvenAt g X)
      (factor : ∏ e ∈ X, factor c e = 1)
      (balance : ∃ f : E → Bool, ∀ v, ∑ e ∈ X, contribution g c v e (f e) = 0)
      (rest : Strips g c r (S \ X) R) : Strips g c r S R

theorem strip (g : Ends E V) (c : Ends E Bool) (r : ℕ) (S : Finset E) :
    ∃ R, Strips g c r S R ∧ Reduced g c R r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : Reduced g c S r
    · exact ⟨S,.stop S,h⟩
    unfold Reduced at h
    push Not at h
    obtain ⟨X,hx,hn,he,⟨v,hv⟩,hr,hf⟩ := h
    have hs : S \ X ⊂ S := by
      obtain ⟨e,he⟩ := hn
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hx he))).2 he⟩
    obtain ⟨R,ha,hb⟩ := ih _ hs
    obtain ⟨p,cs,_,hh⟩ := even_signs hv he c
    obtain ⟨f,_,hu⟩ := hh true (fun _ => true)
    exact ⟨R,.take hx hr he hf ⟨f,fun v => by simpa [hf] using hu v⟩ ha,hb⟩

lemma Strips.sub (h : Strips g c r S R) : R ⊆ S := by
  induction h with
  | stop => exact Subset.refl _
  | take _ _ _ _ _ _ ih => exact ih.trans sdiff_subset

lemma Strips.factor (h : Strips g c r S R) :
    ∏ e ∈ R, Signs.factor c e = ∏ e ∈ S, Signs.factor c e := by
  induction h with
  | stop => rfl
  | take hs _ _ hf _ _ ih =>
    rw [ih,← prod_sdiff hs (f := Signs.factor c),hf,mul_one]

lemma Strips.even (h : Strips g c r S R) (hf : Disjoint F S)
    (hs : EvenAt g (F ∪ S)) : EvenAt g (F ∪ R) := by
  induction h with
  | stop => exact hs
  | @take S R X hx _ he _ _ _ ih =>
    apply ih (hf.mono_right sdiff_subset)
    have hh : F ∪ (S \ X) = (F ∪ S) \ X := by
      ext e
      by_cases h : e ∈ F
      · have hn : e ∉ X := fun he => disjoint_left.mp hf h (hx he)
        simp [h,hn]
      · simp [h]
    rw [hh]
    exact even_diff (hx.trans subset_union_right) hs he

end LinearArboricity.Terminal.Links
