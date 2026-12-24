import LinearArboricity.WaitingStrip

/-! Charge the exceptional edges at distinct tails within the forest
and within the disjoint short circuits. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r : ℕ}

noncomputable def exceptional (g : Ends E V) (R : Finset E) (r : ℕ) :=
  R.filter fun e => ∃ X ⊆ R, Circuit g X ∧ X.card ≤ r ∧ e ∈ X

noncomputable def ordinary (g : Ends E V) (R : Finset E) (r : ℕ) :=
  R \ exceptional g R r

lemma no_even (hs : X ⊆ ordinary g R r) (hn : X.Nonempty)
    (he : EvenAt g X) (hr : X.card ≤ r) : False := by
  obtain ⟨Y,hy,hc⟩ := exists_min hn he
  obtain ⟨e,he⟩ := hc.nonempty
  have hh := hy.trans hs
  obtain ⟨hu,hv⟩ := mem_sdiff.mp (hh he)
  exact hv (mem_filter.mpr ⟨hu,Y,hh.trans sdiff_subset,hc,(card_le_card hy).trans hr,he⟩)

lemma Reduced.orient (h : Reduced g c R r) :
    ∃ b : E → Bool, Set.InjOn (fun e => g e (b e)) ↑(exceptional g R r) := by
  have ho (X : Finset E) : ∃ b : E → Bool, Circuit g X →
      ∀ e ∈ X, ∀ f ∈ X, g e (b e) = g f (b f) → e = f := by
    by_cases h : Circuit g X
    · obtain ⟨b,hb⟩ := h.orient
      exact ⟨b,fun _ => hb⟩
    · exact ⟨fun _ => false, fun he => False.elim (h he)⟩
  choose b hb using ho
  have hx (e) : ∃ X, e ∈ exceptional g R r → X ⊆ R ∧ Circuit g X ∧ X.card ≤ r ∧ e ∈ X := by
    by_cases he : e ∈ exceptional g R r
    · obtain ⟨X,hh⟩ := (mem_filter.mp he).2
      exact ⟨X,fun _ => hh⟩
    · exact ⟨∅,fun h => False.elim (he h)⟩
  choose X hx using hx
  refine ⟨fun e => b (X e) e,?_⟩
  intro e he f hf hg
  obtain ⟨hu,ha,hr,he⟩ := hx e he
  obtain ⟨hv,hb',hs,hf⟩ := hx f hf
  by_cases hh : X e = X f
  · dsimp only at hg
    rw [hh] at he hg
    exact hb _ hb' _ he _ hf hg
  · exact False.elim (h.vertex_disjoint ha hb' hu hv hr hs hh he hf _ _ hg)

theorem charges (h : Reduced g c R r) (hf : Disjoint F R)
    {b : E → Bool} (hb : Set.InjOn (fun e => g e (b e)) ↑F) :
    ∃ a : E → Bool, ∀ v,
      ((F ∪ exceptional g R r).filter fun e => g e (a e) = v).card ≤ 2 := by
  obtain ⟨u,hu⟩ := h.orient
  let a := fun e => if e ∈ F then b e else u e
  refine ⟨a,?_⟩
  intro v
  let P := fun e => g e (a e) = v
  have h1 : (F.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨he,h1⟩ := mem_filter.mp he
    obtain ⟨hf,h2⟩ := mem_filter.mp hf
    unfold P a at h1 h2
    rw [if_pos he] at h1
    rw [if_pos hf] at h2
    exact hb he hf (h1.trans h2.symm)
  have h2 : ((exceptional g R r).filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf'
    obtain ⟨he,h1⟩ := mem_filter.mp he
    obtain ⟨hf',h2⟩ := mem_filter.mp hf'
    have hne := disjoint_right.mp hf (mem_filter.mp he).1
    have hnf := disjoint_right.mp hf (mem_filter.mp hf').1
    unfold P a at h1 h2
    rw [if_neg hne] at h1
    rw [if_neg hnf] at h2
    exact hu he hf' (h1.trans h2.symm)
  rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add h1 h2)

end LinearArboricity.Terminal.Links
