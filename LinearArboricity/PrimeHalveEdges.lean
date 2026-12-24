import LinearArboricity.PrimeHalveGraph

/-! Reading the real subgraph selected by a sign and comparing
its incidence at a slot with the signed dart count. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Project.Level
open Signs Splitting Links Fragments

universe u

variable {V I J W : Type u} [Fintype V] [Fintype I] [Fintype W] [Fintype J]
    {D : Input (W × V) I (J × W)} {L : W → SimpleGraph V} {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {c k d : ℕ}

variable (z : Inputs D L T p c → Bool)

def child (i : W) (b : Bool) : SimpleGraph V where
  Adj v u := (L i).Adj v u ∧ ∃ e : RealEdge (sheets L),
    e.val = s((i,v),(i,u)) ∧ z (.inl e) = b
  symm := by
    rintro v u ⟨h,e,he,hz⟩
    exact ⟨h.symm,e,he.trans Sym2.eq_swap,hz⟩
  loopless := fun _ h => h.1.ne rfl

omit [Fintype J] in
lemma partition (i : W) (v u : V) :
    (L i).Adj v u ↔ ∃! b, (child z i b).Adj v u := by
  constructor
  · intro h
    let e : RealEdge (sheets L) := ⟨s((i,v),(i,u)),mem_edgeFinset.mpr ⟨rfl,h⟩⟩
    refine ⟨z (.inl e),⟨h,e,rfl,rfl⟩,?_⟩
    rintro b ⟨_,f,hf,hb⟩
    have hh : f = e := Subtype.ext hf
    exact hb.symm.trans (congrArg (fun r => z (.inl r)) hh)
  · rintro ⟨_,h,_⟩
    exact h.1

omit [Fintype J] in
lemma child_le (i : W) (b : Bool) : child z i b ≤ L i := fun _ _ h => h.1

omit [Fintype J] in
lemma retained {x y : W × V} {b : Bool} (h : (sheets (fun i => child z i b)).Adj x y) :
    ∃ e : RealEdge (sheets L), e.val = s(x,y) ∧ z (.inl e) = b := by
  rcases x with ⟨i,v⟩
  rcases y with ⟨j,u⟩
  have hh : i = j := h.1
  subst j
  exact h.2.2

omit [Fintype J] in
lemma count_real (a : (W × V) × Bool) (b : Bool) :
    (usedAt (sheets (fun i => child z i b)) T p a).card ≤
      ∑ e : RealEdge (sheets L), if z (.inl e) = b then
        inc (ends D L T p c) (.inl e) (.inl a) else 0 := by
  let R := univ.filter fun e : RealEdge (sheets L) =>
    z (.inl e) = b ∧ ∃ q, ends D L T p c (.inl e) q = .inl a
  refine le_trans (b := R.card) ?_ ?_
  · refine le_trans ?_ (card_image_le (s := R) (f := Subtype.val))
    apply card_le_card_of_injOn (fun y => s(a.1,y))
    · intro y hy
      simp only [Finset.mem_coe,usedAt,mem_filter,mem_neighborFinset] at hy
      obtain ⟨hy,ha⟩ := hy
      obtain ⟨e,he,hb⟩ := retained z hy
      obtain ⟨q,hq,hq'⟩ := ends_at he
      refine mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hb,q,?_⟩,he⟩
      simp only [ends,hq,hq',ha]
    · intro x _ y _ he
      rcases Sym2.eq_iff.mp he with h|h
      · exact h.2
      · exact h.2.trans h.1
  · rw [show R.card = ∑ _ ∈ R, 1 by simp]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (subset_univ R))
    intro e he
    obtain ⟨_,hz,q,hq⟩ := mem_filter.mp he
    rw [if_pos hz,inc]
    cases q <;> simp [hq]

end LinearArboricity.Terminal.Project.Level
