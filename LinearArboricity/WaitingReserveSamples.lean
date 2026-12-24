import LinearArboricity.WaitingReserveData

/-! The numerical and support hypotheses for the final score tests
follow from the reserved samples. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} {G : SimpleGraph V} {k d K : ℕ} {task : J → Task V k} {limit q t low : ℝ}
    {L : W → SimpleGraph V} {tags : J → W → V → Finset I} {T : Finset (W × V)}
    {p : W × V → W × V → Bool} {part : I → Bool}
    {sample : W → Qualified G task d limit → Finset V}

variable {U : Type u} {D : Input (W × V) I U}

omit [Fintype W] in
lemma Saved.tally (h : Saved L tags T p part sample low)
    (hb : ∀ e, (D.place e).2 = part e) (a : Query W G task d limit) :
    low ≤ ∑ x ∈ locations T sample a, points D (blocksAt tags) a x := by
  have he := h.score a.1 a.2
  rw [← h.image a,sum_image (location_inj _ _ _)] at he
  simpa only [points,blocksAt,selected,Outlet.pointsAt,hb,localScore] using he

lemma Saved.samples (h : Saved L tags T p part sample low)
    (hs : Subjects task d q t) (hd : Transfer.Large K d)
    (hk : Transfer.r0*12+6 ≤ K) (hg : ∀ v, G.degree v ≤ d)
    (hw : Fintype.card W ≤ d) (hl : limit ≤ 2*d) (hx : (d:ℝ)/L2 d^126 ≤ low)
    (hb : ∀ e, (D.place e).2 = part e)
    (hv : ∀ j i v e, e ∈ tags j i v → (D.place e).1 = (i,v)) :
    Samples D tags (locations T sample) (blocksAt tags) selected d := by
  refine ⟨?_,fun a => hx.trans (h.tally hb a),?_,?_,?_,
    fun a => qualify_size a.2.property hs hl,query_rows hs hd hk hg hw hl⟩
  · intro a x hx e he
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
    exact (hv _ _ _ _ hj).trans (Prod.ext (mem_filter.mp hx).2.1.symm rfl)
  · intro a
    have hh := h.support a.1 a.2
    rw [← h.image a] at hh
    have he := card_le_card hh
    rw [card_image_of_injOn (location_inj _ _ _)] at he
    exact (Nat.cast_le.mpr he).trans (grounds_size hs a.2.property hl)
  · intro x
    exact query_column hs hd hk hg hw hl _ _ x.val.2
      (fun a ha => h.support a.1 a.2 (mem_filter.mp ha).2.2)
  · intro a x _ e he
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp he
    exact ⟨j,hj,Fragments.mem_tagsAt.mpr ⟨_,_,hv⟩⟩

end LinearArboricity.Terminal.Project
