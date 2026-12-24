import LinearArboricity.FullWireBonds

/-! Read back the color of each vacancy. If its class has two
members, the midpoint equation forces their colors to differ. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Channel Channel.Turn

universe u

variable {V J I U : Type u} [Fintype V] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k : ℕ}
    {σ : Spec V} {S : I → Bag V}

namespace Placement

variable (p : Placement σ S l H k) {i : I} {d e : Sym2 V}
    (f : Dart I V U J k → Bool)

noncomputable def paint (i : I) (e : Sym2 V) :=
  if h : e ∈ S i then f (p.dart h) else false

lemma paint_eq (he : e ∈ S i) : p.paint f i e = f (p.dart he) := dif_pos he

lemma opposite (hc : ∀ i c, (col σ (S i) c).card ≤ 2)
    (hz : ∀ i a, ∑ z ∈ tied p.wire l H i a, Signs.value (f z) = 0)
    (hd : d ∈ S i) (he : e ∈ S i) (hh : σ.cls d = σ.cls e) (hne : d ≠ e) :
    p.paint f i d ≠ p.paint f i e := by
  have hh' : ({d,e} : Bag V) ⊆ col σ (S i) (σ.cls e) :=
    insert_subset (mem_filter.mpr ⟨hd,hh⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨he,rfl⟩))
  have hs : (col σ (S i) (σ.cls e)).card = 2 := le_antisymm (hc _ _)
    ((card_pair hne).symm.le.trans (card_le_card hh'))
  obtain ⟨a,ha⟩ := tag_exists hs
  have hne' : p.dart hd ≠ p.dart he := fun h => hne (p.distinct _ _ h)
  have ht : tied p.wire l H i a = {p.dart hd,p.dart he} := by
    symm
    refine eq_of_subset_of_card_le
      (insert_subset (p.tied_slot hd (by rw [hh]; exact ha)) (singleton_subset_iff.mpr (p.tied_slot he ha))) ?_
    rw [card_pair hne',p.tied_pair ha]
  have h := hz i a
  rw [ht,sum_pair hne'] at h
  rw [p.paint_eq f hd,p.paint_eq f he]
  intro heq
  rw [heq] at h
  cases hu : f (p.dart he) <;> simp [hu,Signs.value] at h

lemma separate (hc : ∀ i c, (col σ (S i) c).card ≤ 2)
    (hz : ∀ i a, ∑ z ∈ tied p.wire l H i a, Signs.value (f z) = 0)
    (i : I) (b : Bool) : Separate σ (Balance.piece (S i) (p.paint f i) b) := by
  intro c
  apply card_le_one.mpr
  intro d hd e he
  obtain ⟨hd,hc'⟩ := mem_filter.mp hd
  obtain ⟨he,hc''⟩ := mem_filter.mp he
  obtain ⟨hd,hb⟩ := mem_filter.mp hd
  obtain ⟨he,hb'⟩ := mem_filter.mp he
  exact by_contra fun hn => p.opposite f hc hz hd he (hc'.trans hc''.symm) hn (hb.trans hb'.symm)

end Placement
end LinearArboricity.Sockets
