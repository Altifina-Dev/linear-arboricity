import LinearArboricity.WaitingLinks

/-! Circuits in a signed multigraph as minimal nonempty even edge
sets. A loop and a pair of parallel edges are allowed. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y Z R : Finset E} {r : ℕ}

structure Circuit (g : Ends E V) (X : Finset E) : Prop where
  nonempty : X.Nonempty
  even : EvenAt g X
  minimal : ∀ Y ⊆ X, Y.Nonempty → EvenAt g Y → X ⊆ Y

def Reduced (g : Ends E V) (c : Ends E Bool) (R : Finset E) (r : ℕ) :=
  ∀ X ⊆ R, X.Nonempty → EvenAt g X → (∃ x, ConnectedAt g X x) → X.card ≤ 2*r →
    ∏ e ∈ X, factor c e ≠ 1

lemma Circuit.connected (h : Circuit g X) (e : E) (he : e ∈ X) (b : Bool) :
    ConnectedAt g X (g e b) := by
  intro T ht hc
  let Y := X.filter fun f => g f false ∈ T
  have hh (f) (hf : f ∈ X) : g f false ∈ T ↔ g f true ∈ T :=
    ⟨hc f hf false,hc f hf true⟩
  have hu : Y.Nonempty :=
    ⟨e,mem_filter.mpr ⟨he,by cases b; exact ht; exact (hh _ he).mpr ht⟩⟩
  have hv : EvenAt g Y := by
    intro v
    by_cases h' : v ∈ T
    · obtain ⟨k,hk⟩ := h.even v
      refine ⟨k,Eq.trans ?_ hk⟩
      apply sum_subset (filter_subset _ _)
      intro f hf hn
      have ha : g f false ∉ T := fun h => hn (mem_filter.mpr ⟨hf,h⟩)
      have hb := mt (hh _ hf).mpr ha
      have hn0 : g f false ≠ v := fun h => ha (h ▸ h')
      have hn1 : g f true ≠ v := fun h => hb (h ▸ h')
      simp [inc,hn0,hn1]
    · refine ⟨0,sum_eq_zero ?_⟩
      intro f hf
      obtain ⟨hf,ha⟩ := mem_filter.mp hf
      have hb := (hh _ hf).mp ha
      have hn0 : g f false ≠ v := fun h => h' (h ▸ ha)
      have hn1 : g f true ≠ v := fun h => h' (h ▸ hb)
      simp [inc,hn0,hn1]
  intro f hf d
  have ha := (mem_filter.mp (h.minimal Y (filter_subset _ _) hu hv hf)).2
  cases d
  · exact ha
  · exact (hh _ hf).mp ha

lemma exists_min (hx : X.Nonempty) (he : EvenAt g X) :
    ∃ Y ⊆ X, Circuit g Y := by
  let T := X.powerset.filter fun Y => Y.Nonempty ∧ EvenAt g Y
  have ht : T.Nonempty := ⟨X,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hx,he⟩⟩
  obtain ⟨Y,hy,h⟩ := exists_min_image T card ht
  obtain ⟨hu,hy,he⟩ := mem_filter.mp hy
  have hu := mem_powerset.mp hu
  refine ⟨Y,hu,hy,he,?_⟩
  intro Z hz hn he
  have hh := h Z (mem_filter.mpr ⟨mem_powerset.mpr (hz.trans hu),hn,he⟩)
  exact (eq_of_subset_of_card_le hz hh).ge

lemma even_diff (hs : Y ⊆ X) (hx : EvenAt g X) (hy : EvenAt g Y) :
    EvenAt g (X \ Y) := by
  intro v
  obtain ⟨k,hk⟩ := hx v
  obtain ⟨j,hj⟩ := hy v
  have he : degree g (X \ Y) v + degree g Y v = degree g X v := sum_sdiff hs
  exact ⟨k-j,by omega⟩

lemma even_union (hd : Disjoint X Y) (hx : EvenAt g X) (hy : EvenAt g Y) :
    EvenAt g (X ∪ Y) := by
  intro v
  obtain ⟨k,hk⟩ := hx v
  obtain ⟨j,hj⟩ := hy v
  have he : degree g (X ∪ Y) v = degree g X v + degree g Y v := sum_union hd
  exact ⟨k+j,by omega⟩

end LinearArboricity.Terminal.Links
