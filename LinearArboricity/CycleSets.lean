import LinearArboricity.Host

/-! A cycle in a graph of maximum degree two is its entire component.
Use its edge set once, even though a closed walk may start at any vertex. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {x y z : V}

omit [Fintype V] in
theorem first_edge {p : G.Walk x y} (hn : ¬ p.Nil) : s(x, p.snd) ∈ p.edges := by
  cases p with
  | nil => exact False.elim (hn .nil)
  | cons => simp

theorem on_cycle (hd : ∀ v, G.degree v ≤ 2) {p : G.Walk z z}
    (hp : p.IsCycle) (hx : x ∈ p.support) (he : G.Adj x y) : s(x, y) ∈ p.edges := by
  let c := p.rotate hx
  have hc : c.IsCycle := hp.rotate hx
  have hs : s(x, c.snd) ∈ c.edges := first_edge hc.not_nil
  have hl : s(x, c.penultimate) ∈ c.edges := by
    simpa only [Walk.snd_reverse, Walk.edges_reverse, List.mem_reverse] using
      first_edge hc.reverse.not_nil
  have heq : ({c.snd, c.penultimate} : Finset V) = G.neighborFinset x := by
    apply eq_of_subset_of_card_le
    · intro v hv
      rw [mem_neighborFinset]
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact c.edges_subset_edgeSet hs
      · exact c.edges_subset_edgeSet hl
    · rw [card_neighborFinset_eq_degree, card_pair hc.snd_ne_penultimate]
      exact hd x
  have hy : y ∈ G.neighborFinset x := by rwa [mem_neighborFinset]
  rw [← heq, mem_insert, mem_singleton] at hy
  rw [← (p.rotate_edges hx).mem_iff]
  rcases hy with rfl | rfl
  · exact hs
  · exact hl

theorem walk_subset_cycle (hd : ∀ v, G.degree v ≤ 2) {p : G.Walk z z}
    (hp : p.IsCycle) (q : G.Walk x y) (hx : x ∈ p.support) :
    ∀ e ∈ q.edges, e ∈ p.edges := by
  induction q with
  | nil => simp
  | cons h q ih =>
    have he := on_cycle hd hp hx h
    intro e he'
    rw [Walk.edges_cons, List.mem_cons] at he'
    rcases he' with rfl | he'
    · exact he
    · exact ih (p.snd_mem_support_of_mem_edges he) e he'

theorem cycle_subset_cycle (hd : ∀ v, G.degree v ≤ 2) {p : G.Walk z z}
    {q : G.Walk y y} (hp : p.IsCycle) (h : x ∈ p.support) (h' : x ∈ q.support) :
    q.edgeSet ⊆ p.edgeSet := by
  intro e he
  exact walk_subset_cycle hd hp (q.rotate h') h e ((q.rotate_edges h').mem_iff.mpr he)

end LinearArboricity.Cycles
