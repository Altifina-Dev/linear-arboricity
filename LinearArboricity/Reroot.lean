import LinearArboricity.Robust

/-! Every edge in a robust graph has a return path avoiding that edge.
The next ear can therefore be started from any nonempty reached set. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} {G : SimpleGraph V} {x y : V}
    {U A : Finset V} {F B : Finset (Sym2 V)}

theorem Internal.next (h : Internal U F) (hr : Robust U F)
    (ha : A.Nonempty) (hs : A ⊆ U) (hb : Internal A B) (hf : ¬ F ⊆ B) :
    ∃ x ∈ A, ∃ y, s(x,y) ∈ F ∧ s(x,y) ∉ B := by
  by_contra! hn
  obtain ⟨z,hz⟩ := ha
  have hh (u v) (he : s(u,v) ∈ F) (hu : u ∈ A) : v ∈ A :=
    (hb u v (hn u hu v he)).2
  have hu : U ⊆ A := by
    intro w hw
    refine (hr s(z,z) (· ∈ A) ?_ z (hs hz) w hw).mp hz
    exact fun u v he _ => ⟨hh u v he,hh v u (by rwa [Sym2.eq_swap])⟩
  apply hf
  intro e he
  obtain ⟨a,b,rfl⟩ : ∃ a b, e = s(a,b) := Sym2.inductionOn e fun a b => ⟨a,b,rfl⟩
  exact hn a (hu (h a b he).1) b he

theorem Robust.return_path (h : Robust U F) (hi : Internal U F)
    (hg : ∀ e ∈ F, e ∈ G.edgeSet) (he : s(x,y) ∈ F) :
    ∃ q : G.Walk y x, q.IsPath ∧ s(x,y) ∉ q.edges ∧ ∀ e ∈ q.edges, e ∈ F := by
  let H := fromEdgeSet (↑(F.erase s(x,y)) : Set (Sym2 V))
  have sub : ∀ e ∈ H.edgeSet, e ≠ s(x,y) ∧ e ∈ F := by
    intro e hh
    unfold H at hh
    rw [edgeSet_fromEdgeSet] at hh
    exact mem_erase.mp hh.1
  have ha (a b) (hh : s(a,b) ∈ F) (hn : s(a,b) ≠ s(x,y)) :
      H.Reachable y a ↔ H.Reachable y b := by
    have e : H.Adj a b := ⟨mem_erase.mpr ⟨hn,hh⟩, (show G.Adj a b from hg _ hh).ne⟩
    exact ⟨fun p => p.trans e.reachable,fun p => p.trans e.symm.reachable⟩
  have reach := (h s(x,y) (H.Reachable y) ha y (hi x y he).2 x (hi x y he).1).mp
    SimpleGraph.Reachable.rfl
  obtain ⟨p,hp⟩ := reach.exists_isPath
  have hend (e) (hh : e ∈ p.edges) := sub e (p.edges_subset_edgeSet hh)
  have he' (e) (hh : e ∈ p.edges) := hg e (hend e hh).2
  refine ⟨p.transfer G he', hp.transfer _, ?_, ?_⟩
  · rw [Walk.edges_transfer]
    exact fun hh => (hend _ hh).1 rfl
  · rw [Walk.edges_transfer]
    exact fun _ hh => (hend _ hh).2

end LinearArboricity.Potential
