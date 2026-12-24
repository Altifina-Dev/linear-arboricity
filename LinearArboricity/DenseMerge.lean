import LinearArboricity.DenseCycleGraph

/-! Uniform reduction to §5.4 from the selection of three strands.
The candidate intervals are the first and last four steps of marked
strands. This restriction suffices by the intact-run proof. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {Q P W : Finset (Cell n)} {A : Board q n} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {g : Job n → Label n}
    {C : Allocation q n} {x y : V} {p : Fin q → V → V}

def OneComponent (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (C : Allocation q n) :=
  ∀ i x, 0 < (joined H f T I F ω g C i).degree x →
    ∃ t ∈ T i, (joined H f T I F ω g C i).Reachable x t

structure WithRuns (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (P W : Finset (Cell n)) (m : ℕ) (μ δ : ℝ) (C : Allocation q n) : Prop where
  subset : P ⊆ W
  degrees : FixedDegrees H f T I F ω g C
  free : OriginalOnFree H f ω C W
  runs : Runs H f T I F ω g C W
  total : (W.card : ℝ) ≤ 30728384720 * μ * m ^ 2
  sparse : ∀ l, ((slice W l).card : ℝ) ≤ 280000000000 * δ * m

lemma DegreeState.withRuns (h : DegreeState H f T I F ω g P Q W m μ δ A)
    (hr : Rerouted H f T I F ω m μ δ P g) (hp : Prepared H U T I p m n μ f F) :
    WithRuns H f T I F ω g P W m μ δ (A.patch.total f ω) :=
  ⟨h.subset.trans h.valid.subset, h.degrees, h.intact hr, h.runs hr hp, h.total, h.sparse⟩

def RunMerging : Prop :=
  ∃ μ δ : ℝ, 0 < μ ∧ μ ≤ 1 / 20 ∧ 0 < δ ∧ δ ≤ 1 / 100000000000000 ∧ 150000 * μ ≤ δ ^ 2 ∧
  ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V]
    {m n q : ℕ} [NeZero n], N ≤ m →
    ∀ {H : SimpleGraph V} {U : Finset V} {T I : Fin q → Finset V}
      {p : Fin q → V → V} {f : Frame U q n} {F : Fin q → SimpleGraph V}
      {ω : Placement n} {P W : Finset (Cell n)} {g : Job n → Label n} {C : Allocation q n},
      Prepared H U T I p m n μ f F → Rerouted H f T I F ω m μ δ P g → RouteScale m μ δ →
      WithRuns H f T I F ω g P W m μ δ C →
      ∃ D, FixedDegrees H f T I F ω g D ∧ OneComponent H f T I F ω g D

theorem merging_of_runs (h : RunMerging.{u}) : ComponentMerging.{u} := by
  obtain ⟨μ, δ, hμ, hs, hd, hd', hg, N, ha⟩ := h
  refine ⟨μ, δ, hμ, hs, hd, hd', hg, N, ?_⟩
  intro V fV nV m n q hn hm H U T I p f F ω P Q W g A hpre hr hscale hA
  obtain ⟨D, hdg, hc⟩ := ha hm hpre hr hscale (hA.withRuns hr hpre)
  refine ⟨D, hdg, ?_⟩
  intro i x _ hx
  have hh : 0 < (joined H f T I F ω g D i).degree x := by
    rwa [hpre.joined_degree, hpre.base_degree]
  obtain ⟨t, ht, he⟩ := hc i x hh
  exact ⟨t, ht, by simpa only [joined, baseGraph, sup_assoc] using he⟩

theorem layouts_of_runs (h : RunMerging.{u}) : TemplateLayouts.{u} :=
  layouts_of_merging (merging_of_runs h)

theorem extension_of_runs (h : RunMerging.{u}) : DenseExtension.{u} :=
  extension_of_merging (merging_of_runs h)

end LinearArboricity.Dense.Template
