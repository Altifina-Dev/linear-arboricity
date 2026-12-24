import LinearArboricity.WaitingBorder

/-! Disjoint connected blocks of links. The blocks contain exactly
s links of a specified kind, such as the restricted links. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {A S R F T X Y : Finset E}
    {s : ℕ} {u v w : V} {e f : E} {C : Finset (Finset E)}

structure Packing (g : Ends E V) (S A : Finset E) (s : ℕ) (C : Finset (Finset E)) : Prop where
  inside : ∀ X ∈ C, X ⊆ S
  size : ∀ X ∈ C, (X ∩ A).card = s
  rooted : ∀ X ∈ C, ∃ v, ConnectedAt g X v
  unique : ∀ X ∈ C, ∀ Y ∈ C, ∀ e ∈ X, e ∈ Y → X = Y
  short : ∀ X ⊆ S, Disjoint X (C.biUnion id) → ∀ v, ConnectedAt g X v → (X ∩ A).card < s

theorem packing (g : Ends E V) (S A : Finset E) (hs : 0 < s) : ∃ C, Packing g S A s C := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ X ⊆ S, ∃ v, ConnectedAt g X v ∧ s ≤ (X ∩ A).card
    · obtain ⟨X,hx,v,hv,hh⟩ := h
      obtain ⟨Y,hy,hu,he,_⟩ := grow hv A hh
      have hy := hy.trans hx
      have ht : S \ Y ⊂ S := by
        obtain ⟨e,he⟩ := card_pos.mp (hs.trans_eq he.symm)
        have hh := (mem_inter.mp he).1
        exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hy hh))).2 hh⟩
      obtain ⟨C,hC⟩ := ih _ ht
      refine ⟨insert Y C,?_,?_,?_,?_,?_⟩
      · intro B hb
        rcases mem_insert.mp hb with rfl|hb
        · exact hy
        · exact (hC.inside _ hb).trans sdiff_subset
      · intro B hb
        rcases mem_insert.mp hb with rfl|hb
        · exact he
        · exact hC.size _ hb
      · intro B hb
        rcases mem_insert.mp hb with rfl|hb
        · exact ⟨v,hu⟩
        · exact hC.rooted _ hb
      · intro B hb D hd e h1 h2
        rcases mem_insert.mp hb with rfl|hb' <;> rcases mem_insert.mp hd with rfl|hd'
        · rfl
        · exact False.elim ((mem_sdiff.mp (hC.inside _ hd' h2)).2 h1)
        · exact False.elim ((mem_sdiff.mp (hC.inside _ hb' h1)).2 h2)
        · exact hC.unique _ hb' _ hd' e h1 h2
      · intro B hb hd
        rw [biUnion_insert] at hd
        refine hC.short B ?_ (hd.mono_right subset_union_right)
        exact fun e he => mem_sdiff.mpr ⟨hb he,fun h =>
          disjoint_left.mp hd he (mem_union_left _ h)⟩
    · refine ⟨∅,by simp,by simp,by simp,by simp,?_⟩
      exact fun X hx _ v hv => lt_of_not_ge fun hh => h ⟨X,hx,v,hv,hh⟩

variable [Fintype V]

lemma reroot (h : ConnectedAt g X v) (hu : u ∈ nodes g X) : ConnectedAt g X u := by
  intro T ht hc
  by_cases hv : v ∈ T
  · exact h T hv hc
  · have hs : stable g X (Tᶜ) := by
      intro e he b hb
      rw [mem_compl] at hb ⊢
      exact fun h' => hb (by simpa using hc e he (!b) h')
    exact False.elim ((mem_compl.mp (all_nodes h (mem_compl.mpr hv) hs hu)) ht)

lemma crosses (h : ConnectedAt g Y v) (hy : Y ⊆ S)
    (hu : (Y ∩ X).Nonempty) (hf : ¬ Y ⊆ X) :
    ∃ e ∈ Y, e ∈ border g X S := by
  obtain ⟨e,he⟩ := hu
  obtain ⟨hy',hx⟩ := mem_inter.mp he
  by_contra! hn
  have hc : stable g Y (nodes g X) := by
    intro f hh b hb
    by_cases he : f ∈ X
    · exact node he _
    · exact False.elim (hn f hh (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy hh,he⟩,b,hb⟩))
  apply hf
  intro f hh
  have hh' := reroot h (node hy' false) (nodes g X) (node hx false) hc f hh false
  exact Classical.byContradiction fun he => hn f hh
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy hh,he⟩,false,hh'⟩)

end LinearArboricity.Terminal.Links
