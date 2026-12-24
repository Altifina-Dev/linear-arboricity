import LinearArboricity.FullWireTags

/-! Exactly two tied vacancies meet each used midpoint, and it
cannot be the midpoint of any surviving real edge. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Channel Channel.Turn

universe u

variable {V J I U : Type u} [Fintype V] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k : ℕ}
    {σ : Spec V} {S : I → Bag V}

namespace Placement

variable (p : Placement σ S l H k) {i : I} {c e : Sym2 V}

lemma tied_pair (h : tag σ (S i) c = some e) : (tied p.wire l H i e).card = 2 := by
  obtain ⟨hc,_,he⟩ := tag_info h
  rw [← hc]
  symm
  refine card_bij (fun d hd => p.dart (mem_filter.mp hd).1) ?_ ?_ ?_
  · intro d hd
    exact p.tied_slot _ (by rw [(mem_filter.mp hd).2,h])
  · intro d hd d' hd' hh
    exact p.distinct _ _ hh
  · intro a ha
    obtain ⟨d,hd,he',hh⟩ := p.tied_info ha
    exact ⟨d,mem_filter.mpr ⟨hd,(tag_info hh).2.2.symm.trans he⟩,he'⟩

lemma bonds (hc : ∀ i j e, e ∈ S i → e ∉ (H j).edgeSet) : Bonds p.wire l H := by
  constructor
  · intro i x t _ ht
    unfold wire
    split
    · rename_i h
      have hh := p.low _ _ h.choose_spec.1
      rw [h.choose_spec.2.2] at hh
      omega
    · rfl
  · intro i j x t e _ h
    obtain ⟨d,hd,_,_,hh⟩ := p.wire_info h
    exact hc i j e (tag_info hh).2.1
  · intro i e
    by_cases h : (tied p.wire l H i e).Nonempty
    · obtain ⟨a,ha⟩ := h
      obtain ⟨d,hd,_,hh⟩ := p.tied_info ha
      exact ⟨1,p.tied_pair hh⟩
    exact ⟨0,by rw [not_nonempty_iff_eq_empty.mp h,card_empty]⟩

end Placement
end LinearArboricity.Sockets
