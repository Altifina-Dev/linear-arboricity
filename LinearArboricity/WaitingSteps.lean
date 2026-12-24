import LinearArboricity.WaitingSegmentCode

/-! The number of segments through one ordinary edge. The raw-edge
preimage is covered by one route with at most M real edges. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Sequence Directions Trace Signs

universe u

variable {V W : Type u} {E : Type*} [Fintype W] {G : SimpleGraph W} {b M r : ℕ}
    {g : Ends E V} {R : Finset E}

structure Routes (G : SimpleGraph W) (raw : Sym2 W → E) (M : ℕ) where
  route : E → Sequence G
  short : ∀ e, (route e).len ≤ M
  hits : ∀ e ∈ G.edgeSet, (route (raw e)).hit e

noncomputable def steps (g : Ends E V) (R : Finset E) (r : ℕ) (raw : Sym2 W → E)
    (i : Segment G b) :=
  ((range b).filter fun k => raw ((rep i).edge k) ∈ ordinary g R r).image
    fun k => endpoints g (raw ((rep i).edge k))

variable {raw : Sym2 W → E}

omit [Fintype W] in
lemma steps_size (i : Segment G b) : (steps g R r raw i).card ≤ b :=
  card_image_le.trans ((card_filter_le _ _).trans (card_range _).le)

omit [Fintype W] in
lemma steps_edge (hr : 2 ≤ r) (i : Segment G b) :
    ∀ e ∈ steps g R r raw i, e ∈ (graph g (ordinary g R r)).edgeSet := by
  intro e he
  obtain ⟨k,hk,rfl⟩ := mem_image.mp he
  exact ordinary_edge hr (mem_filter.mp hk).2

lemma steps_count (hr : 2 ≤ r) (hd : ∀ v, G.degree v ≤ 4)
    (D : Routes G raw M) (z : Sym2 V) :
    (univ.filter fun i : Segment G b => z ∈ steps g R r raw i).card ≤ M*2*b*4^b := by
  let T := univ.filter fun i : Segment G b => z ∈ steps g R r raw i
  obtain ⟨f,hf⟩ := addresses hd
  rcases T.eq_empty_or_nonempty with h|⟨j,hj⟩
  · exact (card_eq_zero.mpr h).le.trans (Nat.zero_le _)
  obtain ⟨a,ha,ha'⟩ := mem_image.mp (mem_filter.mp hj).2
  let e := raw ((rep j).edge a)
  have he : e ∈ ordinary g R r := (mem_filter.mp ha).2
  have he' : endpoints g e = z := ha'
  let Q := D.route e
  have hh (i : ↥T) : ∃ k : Fin b, ∃ l : Fin M, ∃ d : Bool,
      (rep i.val).atV k.val = Q.atV (if d then l.val+1 else l.val) := by
    obtain ⟨k,hk,hz⟩ := mem_image.mp (mem_filter.mp i.property).2
    obtain ⟨hk,ho⟩ := mem_filter.mp hk
    have hu := mem_range.mp hk
    have ht : (rep i.val).len = b := rep_bad i.val
    have hv := D.hits _ (show (rep i.val).edge k ∈ G.edgeSet from
      (rep i.val).adj k (hu.trans_eq ht.symm))
    rw [simple hr ho he (hz.trans he'.symm)] at hv
    obtain ⟨l,hl,hl'⟩ := hv
    refine ⟨⟨k,hu⟩,⟨l,hl.trans_le (D.short e)⟩,?_⟩
    rcases Sym2.eq_iff.mp hl' with ⟨hh,_⟩|⟨_,hh⟩
    · exact ⟨false,hh.symm⟩
    · exact ⟨true,hh.symm⟩
  choose k l d hd using hh
  let code := fun i : ↥T => (l i,d i,k i,word f (k i) (rep i.val))
  have hi : Function.Injective code := by
    intro i j h
    obtain ⟨hl,hd',hk,hw⟩ := (show l i = l j ∧ d i = d j ∧ k i = k j ∧
        word f (k i) (rep i.val) = word f (k j) (rep j.val) from by simpa [code] using h)
    rw [hk] at hw
    refine Subtype.ext (segment_eq hf ?_ hw)
    rw [← hk,hd i,hl,hd',hk,hd j]
  have hc := Fintype.card_le_of_injective code hi
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_fun,mul_assoc] using hc

end LinearArboricity.Terminal.Links
