import LinearArboricity.FullWirePlace

/-! A class of two sockets uses a representative in that same class.
Lone sockets leave the other end of their vacancy unchanged. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Channel Channel.Turn

universe u

variable {V J I U : Type u} [Fintype V] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k : ℕ}
    {σ : Spec V} {S : I → Bag V}

omit [Fintype V] in
lemma two_present {T : Bag V} (h : T.card = 2) : T.Nonempty := card_pos.mp (by omega)

noncomputable def tag (σ : Spec V) (T : Bag V) (c : Sym2 V) : Option (Sym2 V) :=
  if h : (col σ T c).card = 2 then some (two_present h).choose else none

omit [Fintype V] in
lemma tag_info {T : Bag V} {c e : Sym2 V} (h : tag σ T c = some e) :
    (col σ T c).card = 2 ∧ e ∈ T ∧ σ.cls e = c := by
  unfold tag at h
  split at h
  · rename_i he
    obtain rfl := Option.some.inj h
    exact ⟨he,mem_filter.mp (two_present he).choose_spec⟩
  contradiction

omit [Fintype V] in
lemma tag_exists {T : Bag V} {c : Sym2 V} (h : (col σ T c).card = 2) :
    ∃ e, tag σ T c = some e := by
  unfold tag
  rw [dif_pos h]
  exact ⟨_,rfl⟩

namespace Placement

variable (p : Placement σ S l H k) {i : I} {x : V} {t : Fin (2*k)} {e d : Sym2 V}

noncomputable def wire : Wiring I V k := fun i x t =>
  if h : ∃ d ∈ S i, σ.site d = x ∧ p.index i d = t.val
    then tag σ (S i) (σ.cls h.choose) else none

lemma wire_slot (he : e ∈ S i) :
    p.wire i (σ.site e) (p.slot he) = tag σ (S i) (σ.cls e) := by
  unfold wire
  split
  · rename_i h
    rw [p.inj i _ e h.choose_spec.1 he h.choose_spec.2.1 h.choose_spec.2.2]
  · rename_i h
    exact (h ⟨e,he,rfl,rfl⟩).elim

lemma wire_info (h : p.wire i x t = some e) :
    ∃ d, ∃ hd : d ∈ S i, σ.site d = x ∧ p.slot hd = t ∧ tag σ (S i) (σ.cls d) = some e := by
  unfold wire at h
  split at h
  · rename_i he
    exact ⟨_,he.choose_spec.1,he.choose_spec.2.1,Fin.ext he.choose_spec.2.2,h⟩
  contradiction

lemma tied_slot (hd : d ∈ S i) (hh : tag σ (S i) (σ.cls d) = some e) :
    p.dart hd ∈ tied p.wire l H i e :=
  mem_image.mpr ⟨(σ.site d,p.slot hd),mem_filter.mpr ⟨mem_univ _,
    p.fits i d hd,(p.wire_slot hd).trans hh⟩,rfl⟩

lemma tied_info {a : Dart I V U J k} (h : a ∈ tied p.wire l H i e) :
    ∃ d, ∃ hd : d ∈ S i, p.dart hd = a ∧ tag σ (S i) (σ.cls d) = some e := by
  obtain ⟨⟨x,t⟩,hy,rfl⟩ := mem_image.mp h
  obtain ⟨d,hd,hx,ht,hh⟩ := p.wire_info (mem_filter.mp hy).2.2
  exact ⟨d,hd,by rw [dart,hx,ht],hh⟩

end Placement
end LinearArboricity.Sockets
