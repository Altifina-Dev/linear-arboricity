import LinearArboricity.WaitingSiblings

/-! Blocking a forest edge requests permission at its child and at
either the parent or the partner's child. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal
open Signs

variable {V E : Type*} {g : Ends E V} {A U : Finset V} {S F K : Finset E}
    {b : E → Bool} {m : E → E}

noncomputable def permits (g : Ends E V) (b : E → Bool) (m : E → E) (e : E) : Finset V :=
  {g e (b e), if m e = e then g e (!(b e)) else g (m e) (b (m e))}

noncomputable def requests (g : Ends E V) (F : Finset E) (b : E → Bool)
    (m : E → E) (v : V) := F.filter fun e => v ∈ permits g b m e

lemma Spans.requests_le (h : Spans g S A U F b)
    (a : Pairing F (fun e => g e (!(b e))) m) (v : V) :
    (requests g F b m v).card ≤ 3 := by
  let C := F.filter fun e => g e (b e) = v
  let P := F.filter fun e => m e = e ∧ g e (!(b e)) = v
  have hc : C.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro e he f hf
    obtain ⟨he, he'⟩ := mem_filter.mp he
    obtain ⟨hf, hf'⟩ := mem_filter.mp hf
    exact h.unique e he f hf (he'.trans hf'.symm)
  have hp : P.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro e he f hf
    obtain ⟨he, he', hy⟩ := mem_filter.mp he
    obtain ⟨hf, hf', hz⟩ := mem_filter.mp hf
    exact a.single e he f hf he' hf' (hy.trans hz.symm)
  have hs : requests g F b m v ⊆ C ∪ C.image m ∪ P := by
    intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    rcases mem_insert.mp hv with h1 | h2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,h1.symm⟩))
    · have h2 := (mem_singleton.mp h2).symm
      split at h2
      · rename_i h3
        exact mem_union_right _ (mem_filter.mpr ⟨he,h3,h2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨m e,mem_filter.mpr ⟨a.inside _ he,h2⟩,a.twice _ he⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add hc (card_image_le.trans hc))) hp))

lemma Spans.untouched (h : Spans g S A U F b)
    (a : Pairing F (fun e => g e (!(b e))) m)
    (hk : ∀ e ∈ K, m e ≠ e → m e ∉ K) (X : V → Prop)
    (hx : Same A X) (hc : ∀ e ∈ S, e ∉ K → OnSide g X e)
    (hn : ∀ v, X v → Disjoint K (requests g F b m v)) :
    ∀ e ∈ S, g e false ∈ A ∪ U → g e true ∈ A ∪ U → OnSide g X e := by
  refine h.covers X hx ?_
  intro e he
  by_cases hke : e ∈ K
  · have hs (v) (hv : v ∈ permits g b m e) : ¬X v :=
      fun hh => disjoint_left.mp (hn v hh) hke (mem_filter.mpr ⟨he,hv⟩)
    have hy : ¬X (g e (b e)) := hs _ (mem_insert_self _ _)
    have hz : ¬X (g e (!(b e))) := by
      by_cases hh : m e = e
      · exact hs _ (mem_insert_of_mem (mem_singleton.mpr (if_pos hh).symm))
      · have ho := hc (m e) (h.subset (a.inside _ he)) (hk e hke hh)
        have h1 := (same_iff _ _ _ (b (m e))).mp ho
        have h2 : g (m e) (!(b (m e))) = g e (!(b e)) := a.partner _ he
        rw [h2] at h1
        exact fun hh' => hs _ (mem_insert_of_mem (mem_singleton.mpr (if_neg hh).symm))
          (h1.mpr hh')
    exact (same_iff _ _ _ (b e)).mpr (iff_of_false hy hz)
  · exact hc _ (h.subset he) hke

theorem permissions [Fintype V] (g : Ends E V) (S : Finset E) :
    ∃ (F : Finset E) (b : E → Bool) (m : E → E),
      Spans g S ∅ univ F b ∧ Pairing F (fun e => g e (!(b e))) m ∧
      (∀ v, (requests g F b m v).card ≤ 3) ∧
      ∀ K : Finset E, (∀ e ∈ K, m e ≠ e → m e ∉ K) → ∀ X,
        (∀ e ∈ S, e ∉ K → OnSide g X e) →
        (∃ e ∈ S, ¬ OnSide g X e) → ∃ v, X v ∧ ¬Disjoint K (requests g F b m v) := by
  obtain ⟨F,b,h⟩ := span g S ∅ univ (by simp)
  obtain ⟨m,a⟩ := pair_children F (fun e => g e (!(b e)))
  refine ⟨F,b,m,h,a,h.requests_le a,?_⟩
  rintro K hk X hc ⟨e,he,hn⟩
  by_contra! hno
  exact hn (h.untouched a hk X (by simp [Same]) hc hno _ he (by simp) (by simp))

end LinearArboricity.Terminal
