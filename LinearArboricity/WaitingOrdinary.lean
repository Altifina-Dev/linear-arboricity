import LinearArboricity.WaitingExceptional

/-! The ordinary graph is simple and has the required girth. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r : ℕ} {u v : V} {e f : E}

def endpoints (g : Ends E V) (e : E) := s(g e false,g e true)

lemma distinct (hr : 1 ≤ r) (he : e ∈ ordinary g R r) : g e false ≠ g e true := by
  intro h
  refine no_even (X := {e}) (singleton_subset_iff.mpr he) (singleton_nonempty _) ?_
    (by simpa using hr)
  intro x
  by_cases hx : g e true = x
  · exact ⟨1,by simp [Signs.degree,inc,h,hx]⟩
  · exact ⟨0,by simp [Signs.degree,inc,h,hx]⟩

lemma simple (hr : 2 ≤ r) : Set.InjOn (endpoints g) ↑(ordinary g R r) := by
  intro e he f hf h
  by_contra hne
  refine no_even (X := {e,f}) (insert_subset he (singleton_subset_iff.mpr hf))
    (by simp) ?_ (card_le_two.trans hr)
  intro v
  have hh : inc g e v = inc g f v := by
    rcases Sym2.eq_iff.mp h with ⟨hu,hv⟩|⟨hu,hv⟩ <;> simp [inc,hu,hv,add_comm]
  exact ⟨inc g f v,by simp [Signs.degree,hne,hh,two_mul]⟩

noncomputable def graph (g : Ends E V) (S : Finset E) :=
  fromEdgeSet (↑(S.image (endpoints g)) : Set (Sym2 V))

lemma dart (ha : (graph g S).Adj u v) :
    ∃ a : Signs.Dart E, a.1 ∈ S ∧ tail g a = u ∧ head g a = v ∧ endpoints g a.1 = s(u,v) := by
  have hh : s(u,v) ∈ (graph g S).edgeSet := ha
  rw [graph,edgeSet_fromEdgeSet] at hh
  obtain ⟨e,he,h⟩ := mem_image.mp hh.1
  rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨(e,false),he,h1,h2,h⟩
  · exact ⟨(e,true),he,h2,h1,h⟩

lemma lift_walk (p : (graph g S).Walk u v) :
    ∃ l, Signs.Route g u l v ∧ (used l).toFinset ⊆ S ∧ (used l).map (endpoints g) = p.edges := by
  induction p with
  | nil => exact ⟨[],.nil _,by simp,rfl⟩
  | @cons u w v h p ih =>
    obtain ⟨l,hl,hs,he⟩ := ih
    obtain ⟨a,ha,hu,hw,h'⟩ := dart h
    refine ⟨a::l,?_,?_,?_⟩
    · rw [← hu]
      exact .cons (hw ▸ hl)
    · rw [used_cons,List.toFinset_cons]
      exact insert_subset ha hs
    · rw [used_cons,List.map_cons,h',he,Walk.edges_cons]

theorem girth (g : Ends E V) (R : Finset E) (r : ℕ) :
    Girth (graph g (ordinary g R r)) r := by
  intro v p hp
  obtain ⟨l,hl,hs,he⟩ := lift_walk p
  have hn := List.Nodup.of_map _ (he.symm ▸ hp.isTrail.edges_nodup :
    ((used l).map (endpoints g)).Nodup)
  have hc : (used l).toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hn,← List.length_map (f := endpoints g),he,Walk.length_edges]
  by_contra! hh
  have hp := hp.three_le_length
  exact no_even hs (card_pos.mp (by omega)) (closed_even hl hn) (hc.trans_le hh)

end LinearArboricity.Terminal.Links
