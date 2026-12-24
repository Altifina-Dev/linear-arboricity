import LinearArboricity.FullDensePairs
import LinearArboricity.ComponentPaths

/-! A prescribed pair gives a path traversing its whole component. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.FullDense

universe u

open Dense

variable {V : Type u} [Fintype V] {M : Finset (Sym2 V)} {F : SimpleGraph V} {x y z : V}

abbrev Live (F : SimpleGraph V) :=
  {c : F.ConnectedComponent // ∃ v, F.connectedComponentMk v = c ∧ 0 < F.degree v}

/-- All edges and all vertices of c occur on a simple x to y path. -/
def WholePath (F : SimpleGraph V) (x y : V) (c : F.ConnectedComponent) :=
  ∃ p : F.Walk x y, p.IsPath ∧ (∀ v, v ∈ p.support ↔ F.connectedComponentMk v = c) ∧
    ∀ v w, s(v,w) ∈ p.edges ↔ F.connectedComponentMk v = c ∧ F.Adj v w

lemma path_for (h : IsLinearForest F) (hx : F.degree x = 1) (hy : F.degree y = 1)
    (hne : x ≠ y) (hr : F.Reachable x y) :
    WholePath F x y (F.connectedComponentMk x) := by
  obtain ⟨p⟩ := hr
  let q := p.bypass
  have hp : q.IsPath := p.bypass_isPath
  have ht (w) : w ∈ q.support ↔ F.connectedComponentMk w = F.connectedComponentMk x := by
    refine ⟨fun hw => ConnectedComponent.sound (Reachable.symm ⟨q.takeUntil w hw⟩),fun hw => ?_⟩
    have hu := ConnectedComponent.exact hw.symm
    clear hw
    rw [reachable_iff_reflTransGen] at hu
    induction hu with
    | refl => exact q.start_mem_support
    | @tail a b _ hab ih =>
      have hh := (mem_neighborFinset _ _ _).mpr hab
      rw [← Paths.closed hp h hx.le hy.le (fun he => (hne he).elim) ih] at hh
      exact q.snd_mem_support_of_mem_edges (Paths.mem.mp hh)
  refine ⟨q,hp,ht,fun v w => ⟨fun hv => ⟨(ht v).mp
    (q.fst_mem_support_of_mem_edges hv), q.adj_of_mem_edges hv⟩,?_⟩⟩
  rintro ⟨hv,hw⟩
  rw [← Paths.mem,Paths.closed hp h hx.le hy.le (fun he => (hne he).elim) ((ht v).mpr hv)]
  exact (mem_neighborFinset _ _ _).mpr hw

lemma live_endpoint (h : IsLinearForest F) (c : Live F) :
    ∃ x, F.connectedComponentMk x = c.val ∧ F.degree x = 1 := by
  obtain ⟨v,hv,hd⟩ := c.property
  obtain ⟨x,hr,hx⟩ := reaches_leaf h v
  refine ⟨x,(ConnectedComponent.sound hr.symm).trans hv,?_⟩
  by_cases he : v = x
  · subst x
    omega
  obtain ⟨p⟩ := hr
  have hp := (F.degree_pos_iff_exists_adj x).mpr
    ⟨_,(p.adj_penultimate (Walk.not_nil_of_ne he)).symm⟩
  omega

end LinearArboricity.FullDense
