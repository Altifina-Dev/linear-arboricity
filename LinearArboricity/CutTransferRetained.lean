import LinearArboricity.CutTransferMatchExits

/-!
A joined circuit is represented by a Boolean indicator on the ports
invariant under both pairings. When the circuit has no temporary edge,
a port followed along an old path to an unmatched end is paired
directly to that end. This is the only property of the contraction
needed to recognize the retained exits as long paths on the circuit.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Cut.Join Body LinearArboricity.Scale Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type u} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}
    {f : V → Bool} {P : Finset (Link V n)} {L : Sym2 V → Prop} {e : Sym2 V}
    {W : Sym2 V → Finset (Sym2 Y)}

variable [Fintype I]

noncomputable def participants (P : Finset (Link V n)) (R : I → Fin k → Y → Finset V)
    (c : Fin k) (s : Port P R c → Bool) :=
  (univ.filter fun p ↦ s p).image (labelOf P R c)

structure Joined (M : SimpleGraph V) (P : Finset (Link V n))
    (R : I → Fin k → Y → Finset V) (c : Fin k) (p z : Port P R c → Port P R c)
    (s : Port P R c → Bool) : Prop where
  nonempty : ∃ w, s w = true
  outside : Stable p s
  pool : Stable z s
  segment : ∀ w, s w = true → ∀ y, M.Adj (tokenOf P R c w) y →
    Sum.inr y ∉ P.biUnion vertices → tokenOf P R c (p w) = y

omit [Fintype I] in
lemma StageMatching.mark_port (h : StageMatching T M R d q t a l r f P) (hx : x ∈ R i c v)
    (hf : f x = true) :
    ∃ w : Port P R c, tokenOf P R c w = x ∧ labelOf P R c w = i := by
  have he : x ∈ leftOver P (R i c v) := mem_filter.mpr ⟨hx,fun he ↦
    (by decide : true ≠ false) (hf.symm.trans (h.none_marked he))⟩
  exact ⟨⟨i,v,x,he⟩,rfl,rfl⟩

variable {p z : ∀ c, Port P R c → Port P R c}
    {s : Port P R c → Bool} {Q : I → SimpleGraph Y}

namespace Joined

variable (b : Joined M P R c (p c) (z c) s)
    (h : Replacement p z (labelOf P R) (sideOf T P R) (siteOf P R) Q)

include b

omit [Fintype V] in
lemma present : (participants P R c s).Nonempty := by
  obtain ⟨w,hw⟩ := b.nonempty
  exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ w,hw⟩)⟩

include h

omit [Fintype V] in
lemma member (w : Port P R c) : labelOf P R c w ∈ participants P R c s ↔ s w = true := by
  constructor
  · intro hw
    obtain ⟨w',hw',he⟩ := mem_image.mp hw
    exact (h.circuit c w w' he.symm s b.outside b.pool).trans (mem_filter.mp hw').2
  · intro hw
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ w,hw⟩)

lemma contains (hm : StageMatching T M R d q t a l r f P)
    (he : e ∈ markedPairs (exits M R L c (participants P R c s)) f) :
    ∀ y ∈ e, ∃ w : Port P R c, s w = true ∧ tokenOf P R c w = y := by
  obtain ⟨he,hf⟩ := mem_filter.mp he
  obtain ⟨he,⟨x,hx,i,hi,v,hv⟩,_⟩ := mem_filter.mp he
  obtain ⟨w,hw,hi'⟩ := hm.mark_port hv (hf x hx)
  have hs : s w = true := (b.member h w).mp (hi'.symm ▸ hi)
  intro y hy
  by_cases hn : x = y
  · exact ⟨w,hs,hw.trans hn⟩
  have ha : M.Adj (tokenOf P R c w) y := by
    rw [hw]
    change s(x,y) ∈ M.edgeSet
    have hxy : e = s(x,y) := Sym2.eq_of_ne_mem hn hx hy (by simp) (by simp)
    rw [← hxy]
    exact mem_edgeFinset.mp he
  exact ⟨p c w,(b.outside w).symm.trans hs,b.segment w hs y ha (fun h' ↦
    (by decide : true ≠ false) ((hf y hy).symm.trans (hm.none_marked h')))⟩

lemma selected (hm : StageMatching T M R d q t a l r f P)
    (he : e ∈ markedPairs (exits M R L c (participants P R c s)) f) :
    eligibleWindow M R L c e := by
  have hi (y) (hy : y ∈ e) : inside R c (participants P R c s) y := by
    obtain ⟨w,hs,rfl⟩ := b.contains h hm he y hy
    exact ⟨_,(b.member h w).mpr hs,siteOf P R c w,(mem_filter.mp w.2.2.property).1⟩
  obtain ⟨he,_,hl⟩ := mem_filter.mp (mem_filter.mp he).1
  refine ⟨he,hl.resolve_right ?_,fun y hy ↦ ?_⟩
  · rintro ⟨y,hy,hn⟩
    exact hn (hi y hy)
  · obtain ⟨i,_,v,hv⟩ := hi y hy
    exact ⟨i,mem_univ _,v,hv⟩

end Joined
end LinearArboricity.Cycles.StageRanks
