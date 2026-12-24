import LinearArboricity.DenseForest

/-! A vertex on a simple path uses two incidences when the
two ends are counted once each. For the one-vertex path both
ends coincide. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity
namespace Paths

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {x y z v : V}

noncomputable def neighbors (p : G.Walk x y) (z : V) :=
  univ.filter (fun v => s(z,v) ∈ p.edges)

theorem mem {p : G.Walk x y} : v ∈ neighbors p z ↔ s(z,v) ∈ p.edges := by
  simp [neighbors]

theorem sub (p : G.Walk x y) (z : V) : neighbors p z ⊆ G.neighborFinset z := by
  intro v hv
  exact (mem_neighborFinset _ _ _).mpr (p.edges_subset_edgeSet (mem.mp hv))

theorem incidence {p : G.Walk x y} (h : p.IsPath) (z : V) :
    (neighbors p z).card + (if z = x then 1 else 0) + (if z = y then 1 else 0) =
      if z ∈ p.support then 2 else 0 := by
  induction p with
  | @nil x => by_cases hz : z = x <;> simp [neighbors,hz]
  | @cons x u y hx p ih =>
    have ha := ih h.of_cons
    have hn := (Walk.cons_isPath_iff _ _).mp h
    have he : neighbors (p.cons hx) z =
        if z = x then insert u (neighbors p z)
        else if z = u then insert x (neighbors p z) else neighbors p z := by
      ext t
      split_ifs <;> simp only [mem,Walk.edges_cons,List.mem_cons,Sym2.eq_iff,mem_insert]
      all_goals grind
    simp only [he,Walk.support_cons,List.mem_cons]
    by_cases hz : z = x
    · subst z
      have hh : u ∉ neighbors p x := fun he =>
        hn.2 (p.fst_mem_support_of_mem_edges (mem.mp he))
      simp only [card_insert_of_notMem hh,if_neg hx.ne,true_or,
        ↓reduceIte] at ha ⊢
      rw [if_neg hn.2] at ha
      omega
    simp only [if_neg hz,or_iff_right hz]
    by_cases hu : z = u
    · subst z
      have hh : x ∉ neighbors p u := fun he =>
        hn.2 (p.snd_mem_support_of_mem_edges (mem.mp he))
      rw [if_pos rfl,card_insert_of_notMem hh]
      simpa only [if_pos rfl,add_zero] using ha
    rw [if_neg hu]
    rwa [if_neg hu] at ha

end Paths
end LinearArboricity
