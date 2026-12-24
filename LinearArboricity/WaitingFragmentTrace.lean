import LinearArboricity.WaitingFragmentChoice

/-! Feed the fragment bounds into the tracing lemma. Each segment
can be represented by its own index, independently of the longer
path on which it is encountered. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions Sequence Trace

universe u

variable {V D : Type u} {W E J A U : Type*} [Fintype V] {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r b m n k N l M t : ℕ} {u v : V} {e f : E}
    {hub large : V → Prop} {P : V → J} {w : J → ℝ} {L : ℝ} {π : Continuation V A}
    {x : V → A} {G : SimpleGraph W} {B : Board G (Label E)}
    {Z : D → Finset (Sym2 V)} {T : D → SegmentTest V b} {a : D → Sym2 V → V}

namespace FragmentPlan

variable (p : FragmentPlan g c S R r hub P w k m n L A π x large N)

noncomputable def occupied (i : Label E) := S.filter fun e => p.label e = i

lemma occupied_bound (i : Label E) : (p.occupied i).card ≤ 2*r+6*m+1 := by
  rcases (p.occupied i).eq_empty_or_nonempty with h|⟨e,he⟩
  · simp [h]
  obtain ⟨he',rfl⟩ := mem_filter.mp he
  refine le_trans (card_le_card ?_) (p.size e he')
  intro f hf
  obtain ⟨hf,hh⟩ := mem_filter.mp hf
  rw [← hh]
  exact p.mem f hf

lemma exceptional_bound (i : Label E) :
    (p.occupied i \ ordinary g R r).card ≤ 2*r+2+12*n := by
  rcases (p.occupied i).eq_empty_or_nonempty with h|⟨e,he⟩
  · simp [h]
  obtain ⟨he',rfl⟩ := mem_filter.mp he
  refine le_trans (card_le_card ?_) (p.other e he')
  intro f hf
  obtain ⟨hf,ho⟩ := mem_sdiff.mp hf
  obtain ⟨hf,hh⟩ := mem_filter.mp hf
  rw [← hh]
  exact mem_sdiff.mpr ⟨p.mem f hf,ho⟩

def Represents (R' : Raw B E U l M) (b : ℕ) (Z : D → Finset (Sym2 V)) :=
  ∀ Q : Sequence G, Q.len = l → Q.Eligible R'.rule R'.choice →
    ∀ j ∈ range (l/b), ∃ i, Z i = segmentEdges
      (fun z => R'.id (Q.edge z) ∈ ordinary g R r)
      (fun z => endpoints g (R'.id (Q.edge z))) b j

theorem fragments (hr : 2 ≤ r) (R' : Raw B E U l M)
    (hi : ∀ e ∈ G.edgeSet, R'.id e ∈ S)
    (hs : ∀ e ∈ G.edgeSet, B.sign e = p.label (R'.id e))
    (hf : Represents (g := g) (R := R) (r := r) R' b Z)
    (ho : ∀ i, Oriented large (Z i) (T i) (a i))
    (hc : ∀ i, ¬ (T i).crowded (graph g (ordinary g R r)) π x)
    (hx : ∀ q : Sequence (graph g (ordinary g R r)), Danger large Z b N q → ¬ q.passage π x) :
    Nonempty (Fragments R' (graph g (ordinary g R r))
      (Sequence (graph g (ordinary g R r))) A (2*r+2+12*n) (2*(4+30*n)+1) b) := by
  refine ⟨⟨fun e => e ∈ ordinary g R r,endpoints g,
    fun _ _ he hf => simple hr he hf,fun i => p.occupied i \ ordinary g R r,
    p.exceptional_bound,?_,p.routed,p.count,id,?_,large,π,x,?_,?_⟩⟩
  · intro e he hn
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi _ he,(hs _ he).symm⟩,hn⟩
  · intro e he ho
    rw [hs _ he]
    exact p.cover _ ho
  · intro Q hQ he j hj
    obtain ⟨i,hi⟩ := hf Q hQ he j hj
    rw [← hi]
    exact ⟨T i,a i,ho i,hc i⟩
  · intro Q hQ he f q hq j hj
    obtain ⟨i,hi⟩ := hf Q hQ he j hj
    rw [← hi]
    exact (p.valid f q hq).all hx i

end FragmentPlan
end LinearArboricity.Terminal.Links
