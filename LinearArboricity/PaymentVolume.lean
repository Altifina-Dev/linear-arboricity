import LinearArboricity.PaymentGrant

/-! Incidence bounds for the enumerated cycles. Edge-disjointness
charges each large-list incidence to a different pool edge and
each small-list incidence to a different marked window. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

open Body Scale Waiting Splitting Cycles Cycles.StageRanks Terminal.Sequence

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {n q : ℕ}
    {X Z : Finset V} {H G : SimpleGraph V} {C L : Fin n → SimpleGraph V}
    {k : Fin n → Kind} {t : Fin n → b.Time}
    {B : b.Time → Edges V} {T : b.Time → Tickets V}
    {F : Fin q → SimpleGraph V} {r : Fin q}

lemma grant_incidence (h : ∀ j, Grant b Z H B T (C j) (L j) (k j) (t j))
    (ix : Index F r C) (col : Coloring G F r)
    (i : b.Time) (v : V) :
    ∑ j ∈ (family k .large).filter (fun j => t j = i), (L j).degree v ≤
      ((B i).filter fun e => v ∈ e).card := by
  let S := (family k .large).filter (fun j => t j = i)
  let A (j : Fin n) := (L j).incidenceFinset v
  have hp : (S : Set (Fin n)).PairwiseDisjoint A := by
    intro j _ l _ hn
    refine disjoint_left.mpr fun e hj hl => ?_
    unfold A at hj hl
    rw [incidenceFinset_eq_filter] at hj hl
    exact Set.disjoint_left.mp (ix.separate col hn)
      (edgeSet_mono (h j).sub (mem_edgeFinset.mp (mem_filter.mp hj).1))
      (edgeSet_mono (h l).sub (mem_edgeFinset.mp (mem_filter.mp hl).1))
  have hs : S.biUnion A ⊆ (B i).filter (fun e => v ∈ e) := by
    intro e he
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp he
    obtain ⟨hk,ht⟩ := mem_filter.mp hj
    have hu := (mem_filter.mp hk).2
    have hh := (((h j).stage (by rw [hu]; decide)).pool hu).1
    rw [ht] at hh
    unfold A at hv
    rw [incidenceFinset_eq_filter] at hv
    exact mem_filter.mpr ⟨hh (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
  have he := card_le_card hs
  rw [card_biUnion hp] at he
  simpa only [A,card_incidenceFinset_eq_degree] using he

lemma grant_windows (h : ∀ j, Grant b Z H B T (C j) (L j) (k j) (t j))
    (ix : Index F r C) (col : Coloring G F r)
    (i : b.Time) (v : V) :
    ((family k .small).filter (fun j => t j = i ∧ v ∈ (L j).support)).card ≤
      (T i v).card := by
  let S := (family k .small).filter (fun j => t j = i ∧ v ∈ (L j).support)
  have pick (j : ↥S) : ∃ U ∈ T i v, U.Nonempty ∧ U ⊆ (C j.val).edgeFinset := by
    obtain ⟨hk,ht,hs⟩ := mem_filter.mp j.property
    have hu := (mem_filter.mp hk).2
    have hh := (((h j.val).stage (by rw [hu]; decide)).patch hu).2
    rw [ht] at hh
    refine hh v ?_
    obtain ⟨y,hy⟩ := hs
    exact mem_biUnion.mpr ⟨s(v,y),mem_edgeFinset.mpr hy,by simp⟩
  choose U hu hn hc using pick
  have hi : Function.Injective U := by
    intro j l he
    by_contra ht
    have hh := ix.separate col (show j.val ≠ l.val from fun h => ht (Subtype.ext h))
    obtain ⟨e,he'⟩ := hn j
    have hl := hc j he'
    rw [he] at he'
    exact Set.disjoint_left.mp hh (mem_edgeFinset.mp hl) (mem_edgeFinset.mp (hc l he'))
  have hh : univ.image U ⊆ T i v := by
    intro E he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact hu j
  have he := card_le_card hh
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at he
  exact he

end LinearArboricity.Payment
