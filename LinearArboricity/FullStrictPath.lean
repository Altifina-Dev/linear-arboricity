import LinearArboricity.FullStrictLabels
import LinearArboricity.ComponentPaths

/-! A path counted by the exclusion is a whole component of its
real color graph. Cycles in that color have no ends. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Payment.Ends
open Paths Cycles.StageRanks

universe u

variable {V : Type u} [Fintype V] {k : ℕ} {F : Fin k → SimpleGraph V}
    {c : Fin k} {u v : V}

/-- Endpoints prescribed in advance. The path lists precisely the
vertices and edges of their connected component. -/
def pathWithEnds (G : SimpleGraph V) (x y : V) :=
  ∃ p : G.Walk x y, p.IsPath ∧ (∀ z, z ∈ p.support ↔ G.Reachable x z) ∧
    ∀ z w, s(z,w) ∈ p.edges ↔ G.Reachable x z ∧ G.Adj z w

private lemma all_neighbors {G : SimpleGraph V} (hd : ∀ v, G.degree v ≤ 2)
    {p : G.Walk u v} (hp : p.IsPath) (hu : G.degree u ≤ 1) (hv : G.degree v ≤ 1)
    (he : u = v → G.degree u = 0) {z : V} (hz : z ∈ p.support) :
    neighbors p z = G.neighborFinset z := by
  refine eq_of_subset_of_card_le (sub _ _) ?_
  rw [card_neighborFinset_eq_degree]
  have hi := incidence hp z
  rw [if_pos hz] at hi
  by_cases hx : z = u
  · subst z
    by_cases hy : u = v
    · rw [he hy]
      exact Nat.zero_le _
    rw [if_pos rfl,if_neg hy] at hi
    omega
  rw [if_neg hx] at hi
  by_cases hy : z = v
  · subst z
    rw [if_pos rfl] at hi
    omega
  rw [if_neg hy] at hi
  exact (hd z).trans (by omega)

private lemma complete_path {G : SimpleGraph V} (hd : ∀ v, G.degree v ≤ 2)
    {p : G.Walk u v} (hp : p.IsPath) (hu : G.degree u ≤ 1) (hv : G.degree v ≤ 1)
    (he : u = v → G.degree u = 0) : pathWithEnds G u v := by
  have ht (w) : w ∈ p.support ↔ G.Reachable u w := by
    refine ⟨fun hw => ⟨p.takeUntil w hw⟩,fun hw => ?_⟩
    rw [reachable_iff_reflTransGen] at hw
    induction hw with
    | refl => exact p.start_mem_support
    | @tail a b _ hab ih =>
      have hh := (mem_neighborFinset _ _ _).mpr hab
      rw [← all_neighbors hd hp hu hv he ih] at hh
      exact p.snd_mem_support_of_mem_edges (Paths.mem.mp hh)
  refine ⟨p,hp,ht,fun z w => ⟨fun hzw => ⟨(ht z).mp
    (p.fst_mem_support_of_mem_edges hzw), p.adj_of_mem_edges hzw⟩,?_⟩⟩
  rintro ⟨hz,hzw⟩
  rw [← Paths.mem,all_neighbors hd hp hu hv he ((ht z).mpr hz)]
  exact (mem_neighborFinset _ _ _).mpr hzw

theorem pathColors_iff (hf : ∀ c v, (F c).degree v ≤ 2) :
    c ∈ pathColors F u v ↔ pathWithEnds (F c) u v := by
  constructor
  · intro hm
    by_cases he : u = v
    · subst v
      obtain ⟨x,hx,y,hy,ha⟩ := (mem_filter.mp hm).2
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      obtain ⟨b,_,rfl⟩ := mem_image.mp hy
      have hh : a ≠ b := fun h => ha.1 (by rw [h])
      have hn : (F c).degree u = 0 := by
        by_contra ht
        apply hh
        exact Fin.ext (by omega)
      exact complete_path (hf c) (p := .nil) .nil (by omega) (by omega) (fun _ => hn)
    obtain ⟨p,hp,hu,hv⟩ := (mem_pathColors he).mp hm
    exact complete_path (hf c) hp hu hv (fun h => (he h).elim)
  · rintro ⟨p,hp,_,hed⟩
    have hu := valence hp (hed u) (Reachable.refl _)
    have hv := valence hp (hed v) (show (F c).Reachable u v from ⟨p⟩)
    by_cases he : u = v
    · subst v
      simp at hu
      let x : Tip F := ⟨c,u,⟨0,by omega⟩⟩
      let y : Tip F := ⟨c,u,⟨1,by omega⟩⟩
      refine mem_filter.mpr ⟨mem_univ _,x,mem_allAt.mpr ⟨rfl,rfl⟩,y,
        mem_allAt.mpr ⟨rfl,rfl⟩,?_,rfl,.rfl⟩
      intro hh
      have he : (0:ℕ) = 1 := congrArg (fun z : Tip F => z.2.2.val) hh
      omega
    simp [he,Ne.symm he] at hu hv
    exact (mem_pathColors he).mpr ⟨p,hp,by omega,by omega⟩

end LinearArboricity.Payment.Ends
