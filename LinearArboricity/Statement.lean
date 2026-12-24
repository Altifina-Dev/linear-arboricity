import LinearArboricity.Theorem
import LinearArboricity.ComponentPaths

/-! # Linear arboricity for large degrees

The thresholds below precede the quantifiers for the order and
the graph. The last statement uses just walks and edge membership.
It avoids both the minimum and the degree characterization of paths.
-/

open SimpleGraph
open scoped Classical

namespace LinearArboricity

universe u

theorem ceiling (d : ℕ) : ⌈((d : ℝ) + 1) / 2⌉₊ = d / 2 + 1 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show d + 1 ≤ (d / 2 + 1) * 2 by omega)
  · have hh := Nat.le_ceil (((d:ℝ) + 1) / 2)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)] at hh
    have hu : d+1 ≤ ⌈((d : ℝ) + 1) / 2⌉₊ * 2 := by exact_mod_cast hh
    omega

/-- Theorem 1.2 of v44. -/
theorem regular_linear_arboricity :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.IsRegularOfDegree d → la G = ⌈((d : ℝ) + 1) / 2⌉₊ := by
  obtain ⟨d₀,h⟩ := linear_arboricity.{u}.1
  exact ⟨d₀,fun d hd _ _ _ G hg => (h d hd G hg).trans (ceiling d).symm⟩

/-- The large maximum degree case of Conjecture 1.1. -/
theorem large_maximum_degree :
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      d₀ ≤ G.maxDegree → la G ≤ ⌈((G.maxDegree : ℝ) + 1) / 2⌉₊ := by
  obtain ⟨d₀,h⟩ := linear_arboricity.{u}.2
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

end LinearArboricity
