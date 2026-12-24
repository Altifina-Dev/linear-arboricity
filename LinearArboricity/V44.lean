import LinearArboricity.FullExactFinal
import LinearArboricity.FullProtectAll
import LinearArboricity.FullStageState
import LinearArboricity.Statement

/-! # The linear arboricity theorem via the full exterior problem

This route keeps the marked positions through the split, tests the
actual sides of the expander groups, and uses the path exclusion of
§11 for the matching. The dense extension then gives Theorem 1.2.
-/

open SimpleGraph
open scoped Classical

namespace LinearArboricity.V44

universe u

theorem stages : Sockets.CompleteMain.{u} := by
  intro V _ _ b params σ u₀ δ Y _ hδ hready hclear i s A ha
  obtain ⟨_,_,_,_,_,_,_,p,R,_,_,_,c,F,_,exit,hF,_,_⟩ :=
    Channel.division_all (i := i) params s ha b.walls (hδ i) (hready i) (hclear i)
  exact ⟨c,exit,F,hF.toDistribution,hF.separate,hF.fits⟩

theorem regular_construction : Cycles.Detach.RegularConstruction.{u} :=
  marked_construction_exact_of stages

/-- Theorem 4.2. -/
theorem list_host : Cycles.Detach.ListHostTheorem.{u} :=
  Cycles.Detach.list_host_of_regular regular_construction

/-- Theorem 2.1. -/
theorem exterior : Cycles.Detach.ExteriorTheorem.{u} :=
  Cycles.Detach.exterior_of_list_host list_host

theorem main : RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  reduction_of_supporting_theorems (no_marks exterior) Dense.extension

/-- Theorem 1.2 of v44. -/
theorem regular_linear_arboricity :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.IsRegularOfDegree d → la G = ⌈((d : ℝ) + 1) / 2⌉₊ := by
  obtain ⟨d₀,h⟩ := main.{u}.1
  exact ⟨d₀,fun d hd _ _ _ G hg => (h d hd G hg).trans (ceiling d).symm⟩

/-- The large maximum degree case of Conjecture 1.1. -/
theorem large_maximum_degree :
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      d₀ ≤ G.maxDegree → la G ≤ ⌈((G.maxDegree : ℝ) + 1) / 2⌉₊ := by
  obtain ⟨d₀,h⟩ := main.{u}.2
  exact ⟨d₀,fun G hg => (h G hg).trans_eq (ceiling _).symm⟩

/-- Under one uniform degree bound, the partition itself can be
chosen with the stated number of classes. -/
theorem partition_at_bound :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.maxDegree ≤ d → HasPartition G ⌈((d : ℝ) + 1) / 2⌉₊ := by
  obtain ⟨d₀,h⟩ := regular_linear_arboricity.{u}
  refine ⟨d₀,?_⟩
  intro d hd V fV G hG
  cases isEmpty_or_nonempty V with
  | inl he =>
    exact ⟨fun _ => G,fun _ => ⟨fun v => isEmptyElim v,fun v => isEmptyElim v⟩,
      fun _ => le_rfl,fun x => isEmptyElim x⟩
  | inr hv =>
    obtain ⟨W,fW,hW,H,hr,⟨e⟩⟩ :=
      regular_completion (fun v => (G.degree_le_maxDegree v).trans hG)
    rw [← h d hd H hr]
    exact (la_spec H).pullback e

/-- Explicit path-component version of the conclusion for a
finite simple graph, including isolated vertices. -/
theorem partition_into_linear_forests :
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), d₀ ≤ G.maxDegree →
      ∃ (F : Fin ⌈((G.maxDegree : ℝ) + 1) / 2⌉₊ → SimpleGraph V),
        (∀ i, F i ≤ G) ∧ (∀ x y, G.Adj x y ↔ ∃! i, (F i).Adj x y) ∧
        ∀ i v, ∃ (x y : V) (p : (F i).Walk x y), p.IsPath ∧
          (∀ z, z ∈ p.support ↔ (F i).Reachable v z) ∧
          ∀ z w, s(z,w) ∈ p.edges ↔ (F i).Reachable v z ∧ (F i).Adj z w := by
  obtain ⟨d₀,h⟩ := partition_at_bound.{u}
  refine ⟨d₀,?_⟩
  intro V _ G hG
  obtain ⟨F,hF,hs,hu⟩ := h G.maxDegree hG G le_rfl
  exact ⟨F,hs,hu,fun i => (isLinearForest_iff_component_paths _).mp (hF i)⟩

end LinearArboricity.V44
