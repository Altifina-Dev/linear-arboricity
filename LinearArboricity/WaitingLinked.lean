import LinearArboricity.WaitingAcross

/-! Aggregate the directed real edges of a single fragment. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Sequence Directions Trace Signs LocalLemma Sampling

universe u

variable {V W E : Type u} {J A U : Type*} [Fintype W] [Fintype V] {G : SimpleGraph W}
    {d b M r l N D k m n t : ℕ} {g : Ends E V} {c : Ends E Bool}
    {R S F : Finset E} {s : E → Bool} {hub : V → Prop} {L : ℝ} {raw : Sym2 W → E}
    {P : V → J} {w : J → ℝ} {π : Continuation V A} {x : V → A} {large : V → Prop}
    {B : Board G (Label E)}

noncomputable def directions (Q : Sequence G) :=
  ((range Q.len).image fun i => (Q.atV i,Q.atV (i+1))) ∪
    ((range Q.len).image fun i => (Q.atV (i+1),Q.atV i))

omit [Fintype W] in
lemma direction_size (Q : Sequence G) : (directions Q).card ≤ 2*Q.len := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_range _).le)
    (card_image_le.trans (card_range _).le))

lemma FragmentPlan.arrows (p : FragmentPlan g c S R r hub P w k m n L A π x large N)
    (D : Routes G raw M) (hi : ∀ e ∈ G.edgeSet, raw e ∈ S)
    (hs : ∀ e ∈ G.edgeSet, B.sign e = p.label (raw e)) (i : Label E) :
    (Trace.arrows B i).card ≤ (2*r+6*m+1)*(2*M) := by
  have hc : Trace.arrows B i ⊆ (p.occupied i).biUnion fun e => directions (D.route e) := by
    rintro ⟨u,v⟩ h
    simp only [Trace.arrows,mem_filter,mem_univ,true_and] at h
    obtain ⟨ha,hb⟩ := h
    refine mem_biUnion.mpr ⟨raw s(u,v),mem_filter.mpr ⟨hi _ ha,(hs _ ha).symm.trans hb⟩,?_⟩
    obtain ⟨k,hk,hh⟩ := D.hits s(u,v) ha
    rcases Sym2.eq_iff.mp hh with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_range.mpr hk,Prod.ext h1 h2⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem_range.mpr hk,Prod.ext h2 h1⟩)
  refine (card_le_card hc).trans (card_biUnion_le.trans ?_)
  have hh := sum_le_sum (s := p.occupied i) fun e _ =>
    (direction_size (D.route e)).trans (Nat.mul_le_mul_left _ (D.short _))
  rw [sum_const,smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (p.occupied_bound i))

variable [Fintype E]

structure Linked (g : Ends E V) (c : Ends E Bool) (S : Finset E)
    (hub : V → Prop) (P : V → J) (w : J → ℝ) (k m n : ℕ) (L : ℝ)
    (G : SimpleGraph W) (raw : Sym2 W → E) (U : Type*) (r l t M N : ℕ)
    (label : E → Label E) (sign : E → Bool) : Prop where
  free : (∀ v, ¬hub v → degree g S v ≤ 1) → ∀ i, (loose g S hub label i).card ≤ 2
  cost : ∀ j, ∀ z : Label E → Bool,
    ∑ v ∈ hubs hub P j, |∑ e ∈ S, contribution g c v e (sign e == z (label e))| ≤
      2*(fee k m n (w j) L:ℤ)
  size : ∀ i, (S.filter fun e => label e = i).card ≤ 2*r+6*m+1
  localSize : ∀ i v, degree g (S.filter fun e => label e = i) v ≤
    2*(2*r+2+12*n + (2*(4+30*n)+1)*2)
  familySize : ∀ i Y, Separated g S Y → ∑ v ∈ Y, degree g (S.filter fun e => label e = i) v ≤
    2*(2*r+2+12*n + (2*(4+30*n)+1)*2)
  tests : ∀ (B : Board G (Label E)) (R : Raw B E U l M), R.id = raw →
    (∀ e ∈ G.edgeSet, B.sign e = label (raw e)) →
    DirectTests fair (fun x => ∀ c, Girth (B.graph x c) N)
      (Trace.cost N ((2*r+6*m+1)*(2*M)) t) N

end LinearArboricity.Terminal.Links
