import LinearArboricity.WaitingDelta

/-! If two circuits share an edge there are three circuits in their
union whose signed products multiply to one. This argument uses a
minimal choice of the portion outside the first circuit. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y Z R : Finset E} {r : ℕ}

lemma Circuit.third (hx : Circuit g X) (hy : Circuit g Y) (hne : Y ≠ X)
    (hu : (X ∩ Y).Nonempty) :
    ∃ Z ⊆ X ∪ Y, Circuit g Z ∧ Circuit g (delta X Z) := by
  let T := (X ∪ Y).powerset.filter fun Z => Circuit g Z ∧ Z ≠ X ∧ (X ∩ Z).Nonempty
  have ht : T.Nonempty := ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr (subset_union_right),
    hy,hne,hu⟩⟩
  obtain ⟨Z,hz,hm⟩ := exists_min_image T (fun Z => (Z \ X).card) ht
  obtain ⟨hs,hz,hne,hh⟩ := mem_filter.mp hz
  have hs := mem_powerset.mp hs
  have hv := delta_even hx.even hz.even
  have hd : (delta X Z).Nonempty :=
    (sdiff_nonempty (show ¬ Z ⊆ X from fun h => hne (hz.sub_eq hx h))).mono
      subset_union_right
  refine ⟨Z,hs,hz,hd,hv,?_⟩
  intro W hw hn he
  obtain ⟨U,hu,hc⟩ := exists_min hn he
  have hs' := hu.trans hw
  obtain ⟨hh',hne',hsub⟩ := hz.mixed hc hh hs'
  have hu' : U ∈ T := mem_filter.mpr ⟨mem_powerset.mpr
    (hs'.trans (delta_sub subset_union_left hs)),hc,hne',hh'⟩
  have heq : U \ X = Z \ X := eq_of_subset_of_card_le hsub (hm U hu')
  by_contra ht'
  have hl := even_diff hw hv he
  have hsubset : delta X Z \ W ⊆ X := by
    intro e he
    obtain ⟨he,hne⟩ := mem_sdiff.mp he
    rcases mem_union.mp he with h|h
    · exact (mem_sdiff.mp h).1
    · rw [← heq] at h
      exact False.elim (hne (hu (mem_sdiff.mp h).1))
  have hi := hx.minimal _ hsubset (sdiff_nonempty ht') hl
  obtain ⟨e,he⟩ := hh
  have hin := (mem_sdiff.mp (hi (mem_inter.mp he).1)).1
  obtain ⟨ha,hb⟩ := mem_inter.mp he
  simp [delta,ha,hb] at hin

lemma Reduced.negative (h : Reduced g c R r) (hx : Circuit g X) (hs : X ⊆ R)
    (hr : X.card ≤ 2*r) : ∏ e ∈ X, factor c e = -1 := by
  obtain ⟨e,he⟩ := hx.nonempty
  exact (factor_cases c X).resolve_left (h X hs hx.nonempty hx.even
    ⟨_,hx.connected e he false⟩ hr)

lemma Reduced.edge_disjoint (h : Reduced g c R r) (hx : Circuit g X) (hy : Circuit g Y)
    (hs : X ⊆ R) (ht : Y ⊆ R) (hr : X.card ≤ r) (hr' : Y.card ≤ r) (hne : X ≠ Y) :
    Disjoint X Y := by
  by_contra hn
  obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hn
  obtain ⟨Z,hz,hc,hd⟩ := hx.third hy hne.symm ⟨e,mem_inter.mpr ⟨he,he'⟩⟩
  have hv : (X ∪ Y).card ≤ 2*r := (card_union_le _ _).trans (by omega)
  have hu := union_subset hs ht
  have hm := delta_sub (X := X) subset_union_left hz
  have h1 := h.negative hx hs (by omega)
  have h2 := h.negative hc (hz.trans hu) ((card_le_card hz).trans hv)
  have h3 := h.negative hd (hm.trans hu) ((card_le_card hm).trans hv)
  rw [delta_factor,h1,h2] at h3
  norm_num at h3

lemma Reduced.vertex_disjoint (h : Reduced g c R r) (hx : Circuit g X) (hy : Circuit g Y)
    (hs : X ⊆ R) (ht : Y ⊆ R) (hr : X.card ≤ r) (hr' : Y.card ≤ r) (hne : X ≠ Y)
    {e f : E} (he : e ∈ X) (hf : f ∈ Y) (a b : Bool) : g e a ≠ g f b := by
  intro hu
  have hd := h.edge_disjoint hx hy hs ht hr hr' hne
  have hv : ConnectedAt g (X ∪ Y) (g e a) := by
    intro T ht hc j hj
    rcases mem_union.mp hj with hj|hj
    · exact hx.connected _ he a T ht (fun i hi => hc i (mem_union_left _ hi)) j hj
    · exact hy.connected _ hf b T (hu ▸ ht) (fun i hi => hc i (mem_union_right _ hi)) j hj
  refine h _ (union_subset hs ht) (hx.nonempty.mono subset_union_left)
    (even_union hd hx.even hy.even) ⟨_,hv⟩ ((card_union_le _ _).trans (by omega)) ?_
  rw [prod_union hd,h.negative hx hs (by omega),h.negative hy ht (by omega)]
  norm_num

end LinearArboricity.Terminal.Links
