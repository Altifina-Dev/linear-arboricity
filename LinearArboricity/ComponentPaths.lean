import LinearArboricity.PathIncidences

/-! The degree formulation of a linear forest agrees with
the component formulation in the first paragraph of v44. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity
namespace Paths

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {x y z v : V}

/-- The vertices and edges of the component of v, in path order. -/
def ComponentPath (G : SimpleGraph V) (v : V) :=
  ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧
    (∀ z, z ∈ p.support ↔ G.Reachable v z) ∧
    ∀ z w, s(z,w) ∈ p.edges ↔ G.Reachable v z ∧ G.Adj z w

theorem closed {p : G.Walk x y} (hp : p.IsPath) (h : IsLinearForest G)
    (he : G.degree x ≤ 1) (hf : G.degree y ≤ 1)
    (hs : x = y → G.degree x = 0)
    (hz : z ∈ p.support) : neighbors p z = G.neighborFinset z := by
  refine eq_of_subset_of_card_le (sub _ _) ?_
  rw [card_neighborFinset_eq_degree]
  have hi := incidence hp z
  rw [if_pos hz] at hi
  by_cases hx : z = x
  · subst z
    by_cases hy : x = y
    · rw [hs hy]
      exact Nat.zero_le _
    rw [if_pos rfl,if_neg hy] at hi
    omega
  rw [if_neg hx] at hi
  by_cases hy : z = y
  · subst z
    rw [if_pos rfl] at hi
    omega
  rw [if_neg hy] at hi
  exact (h.2 z).trans (by omega)

theorem path {p : G.Walk x y} (hp : p.IsPath) (h : IsLinearForest G)
    (he : G.degree x ≤ 1) (hf : G.degree y ≤ 1)
    (hs : x = y → G.degree x = 0) (hv : G.Reachable v x) : ComponentPath G v := by
  have ht (w) : w ∈ p.support ↔ G.Reachable v w := by
    refine ⟨fun hw => hv.trans ⟨p.takeUntil w hw⟩,fun hw => ?_⟩
    have hu := hv.symm.trans hw
    clear hw
    rw [reachable_iff_reflTransGen] at hu
    induction hu with
    | refl => exact p.start_mem_support
    | @tail a b _ hab ih =>
      have hh := (mem_neighborFinset _ _ _).mpr hab
      rw [← closed hp h he hf hs ih] at hh
      exact p.snd_mem_support_of_mem_edges (mem.mp hh)
  refine ⟨x,y,p,hp,ht,fun z w => ⟨fun hzw => ⟨(ht z).mp
    (p.fst_mem_support_of_mem_edges hzw), p.adj_of_mem_edges hzw⟩,?_⟩⟩
  rintro ⟨hz,hzw⟩
  rw [← mem,closed hp h he hf hs ((ht z).mpr hz)]
  exact (mem_neighborFinset _ _ _).mpr hzw

theorem exists_path (h : IsLinearForest G) (v : V) : ComponentPath G v := by
  obtain ⟨x,hv,hx⟩ := Dense.reaches_leaf h v
  by_cases hx' : G.degree x = 0
  · exact path (p := .nil) .nil h (by omega) (by omega) (fun _ => hx') hv
  obtain ⟨y,⟨hne,⟨p⟩,hy⟩,_⟩ := Dense.other_endpoint h (x := x) (by omega)
  exact path p.bypass_isPath h (by omega) hy.le (fun he => (hne he.symm).elim) hv

theorem valence {p : G.Walk x y} (hp : p.IsPath)
    (ht : ∀ w, s(z,w) ∈ p.edges ↔ G.Reachable v z ∧ G.Adj z w) (hz : G.Reachable v z) :
    G.degree z + (if z = x then 1 else 0) + (if z = y then 1 else 0) ≤ 2 := by
  have hh : neighbors p z = G.neighborFinset z := by
    ext w
    rw [mem,ht,mem_neighborFinset,and_iff_right hz]
  rw [← card_neighborFinset_eq_degree,← hh,incidence hp]
  split <;> decide

theorem linear (h : ∀ v, ComponentPath G v) : IsLinearForest G := by
  have hd (v : V) : G.degree v ≤ 2 := by
    obtain ⟨x,y,p,hp,_,ht⟩ := h v
    have := valence hp (ht v) (Reachable.refl _)
    omega
  refine ⟨?_,hd⟩
  intro v c hc
  obtain ⟨x,y,p,hp,hv,ht⟩ := h v
  have hr := (hv x).mp p.start_mem_support
  have hh := valence hp (ht x) hr
  rw [Dense.saturated hd hc hr,if_pos rfl] at hh
  omega

end Paths

/-- A component is a path precisely in the sense required here.
Its path traverses every vertex and every edge of the component. -/
theorem isLinearForest_iff_component_paths {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsLinearForest G ↔ ∀ v, Paths.ComponentPath G v :=
  ⟨Paths.exists_path,Paths.linear⟩

end LinearArboricity
