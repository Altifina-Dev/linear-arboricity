import LinearArboricity.Basic
import LinearArboricity.ClusterCounts
import Mathlib.Data.Real.Basic

/-!
The last paragraph of v44 §2.4. The single-cluster theorem is a hypothesis.
All intermediate graphs have vertex type V, including isolated vertices.
-/

open scoped Classical
open Finset

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {q d : ℕ} {η : ℝ}
  {F F' : Fin q → SimpleGraph V} {C : Finset (Finset V)} {U W : Finset V}

/-- Omit the edges internal to any member of C. -/
def outsideClusters (G : SimpleGraph V) (C : Finset (Finset V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∀ U ∈ C, x ∈ U → y ∉ U
  symm _ _ h := ⟨h.1.symm, fun U hU hy hx => h.2 U hU hx hy⟩
  loopless _ h := h.1.ne rfl

omit [Fintype V] in
theorem outsideClusters_empty (G : SimpleGraph V) : outsideClusters G ∅ = G := by
  ext x y
  simp [outsideClusters]

omit [Fintype V] in
theorem outsideClusters_insert (G : SimpleGraph V) (U : Finset V) (C : Finset (Finset V)) :
    outsideClusters G (insert U C) = outsideClusters (outsideClusters G C) {U} := by
  ext x y
  simp [outsideClusters, and_left_comm, and_comm]

/-- At a vertex in a cluster ready to be filled, every incident edge is present
once only the *other* clusters' internal edges are omitted. -/
theorem outsideClusters_neighbors (hdisj : ∀ W ∈ C, Disjoint U W)
    {x : V} (hx : x ∈ U) :
    (outsideClusters G C).neighborFinset x = G.neighborFinset x := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => h.1, fun h => ⟨h, fun W hW hw =>
    False.elim (Finset.disjoint_left.mp (hdisj W hW) hx hw)⟩⟩

/-- Extending each class of an edge partition fixes the color of every old edge. -/
theorem Partitions.adj_iff_of_extension (hF : Partitions G F) (hF' : Partitions H F')
    (he : ∀ i, F i ≤ F' i) {x y : V} (h : G.Adj x y) (i : Fin q) :
    (F' i).Adj x y ↔ (F i).Adj x y := by
  refine ⟨?_, fun hi => he i hi⟩
  intro hi
  obtain ⟨j, hj, _⟩ := (hF.2.2 x y).mp h
  have hij := ((hF'.2.2 x y).mp (hF'.2.1 i hi)).unique hi (he j hj)
  exact hij.symm ▸ hj

theorem cutSize_congr (h : ∀ x ∈ W, ∀ y ∉ W, G.Adj x y ↔ H.Adj x y) :
    cutSize G W = cutSize H W := by
  refine sum_congr rfl fun x hx => congrArg Finset.card ?_
  ext y
  by_cases hy : y ∈ W
  · simp [hy]
  · simp [hy, h x hx y hy]

/-- Filling U has no effect on a disjoint cluster W, even when there are edges
between U and W. -/
theorem cutSize_preserved (hdisj : Disjoint U W)
    (hF : Partitions (outsideClusters G {U}) F) (hF' : Partitions G F')
    (he : ∀ i, F i ≤ F' i) (i : Fin q) :
    cutSize (F' i) W = cutSize (F i) W := by
  refine cutSize_congr fun x hx y _ => ⟨?_, fun h => he i h⟩
  intro hi
  have hxy : (outsideClusters G {U}).Adj x y := by
    refine ⟨hF'.2.1 i hi, fun A hA hxa => ?_⟩
    obtain rfl := mem_singleton.mp hA
    exact False.elim (Finset.disjoint_left.mp hdisj hxa hx)
  exact (hF.adj_iff_of_extension hF' he hxy i).mp hi

/-- The order and degree hypotheses for the cluster in Theorem 2.2. -/
def ClusterRequirements (G : SimpleGraph V) (U : Finset V) (d : ℕ) (η : ℝ) : Prop :=
  (U.card : ℝ) ≤ (1 + η) * d ∧
  ∀ x ∈ U, G.degree x = d ∧ (1 - η) * d ≤ (degIn G U x : ℝ)

/-- The number of colors odd on a cut. -/
noncomputable def oddCount (F : Fin q → SimpleGraph V) (U : Finset V) : ℕ :=
  (univ.filter fun i => Odd (cutSize (F i) U)).card

/-- The two cut hypotheses in Theorem 2.2. Truncated subtraction gives the
vacuous lower bound zero for a cluster larger than d+1. -/
def CutRequirements (F : Fin q → SimpleGraph V) (U : Finset V) (d : ℕ) (η : ℝ) : Prop :=
  (∀ i, (cutSize (F i) U : ℝ) ≤ η * d) ∧ d + 1 - U.card ≤ oddCount F U

/-- The pointwise conclusion of v44 Theorem 2.2 at fixed parameters. -/
def SingleClusterExtension (V : Type u) [Fintype V] (d q : ℕ) (η : ℝ) : Prop :=
  ∀ (G : SimpleGraph V) (U : Finset V) (F : Fin q → SimpleGraph V),
    ClusterRequirements G U d η → Partitions (outsideClusters G {U}) F →
    CutRequirements F U d η → ∃ F', Partitions G F' ∧ ∀ i, F i ≤ F' i

/-- Iterate Theorem 2.2, keeping all colors outside the clusters' interiors. -/
theorem extend_clusters (hstep : SingleClusterExtension V d q η)
    (hdisj : (C : Set (Finset V)).PairwiseDisjoint id)
    (hG : ∀ U ∈ C, ClusterRequirements G U d η)
    (hF : Partitions (outsideClusters G C) F)
    (hcuts : ∀ U ∈ C, CutRequirements F U d η) :
    ∃ F', Partitions G F' ∧ ∀ i, F i ≤ F' i := by
  induction C using Finset.induction_on generalizing F with
  | empty =>
    rw [outsideClusters_empty] at hF
    exact ⟨F, hF, fun _ => le_rfl⟩
  | @insert U C hu ih =>
    have hsub : C ⊆ insert U C := subset_insert _ _
    have hU := mem_insert_self U C
    have huC : ∀ W ∈ C, Disjoint U W := by
      intro W hw
      exact hdisj hU (hsub hw) (fun h => hu (h.symm ▸ hw))
    have hr : ClusterRequirements (outsideClusters G C) U d η := by
      obtain ⟨hs, hd⟩ := hG U hU
      refine ⟨hs, fun x hx => ?_⟩
      unfold SimpleGraph.degree degIn
      rw [outsideClusters_neighbors huC hx]
      exact hd x hx
    rw [outsideClusters_insert] at hF
    obtain ⟨F', hp, he⟩ := hstep _ U F hr hF (hcuts U hU)
    have hcuts' : ∀ W ∈ C, CutRequirements F' W d η := by
      intro W hw
      have hkeep := cutSize_preserved (huC W hw) hF hp he
      simpa only [CutRequirements, oddCount, hkeep] using hcuts W (hsub hw)
    obtain ⟨F'', hp', he'⟩ := ih (hdisj.subset hsub) (fun W hw => hG W (hsub hw)) hp hcuts'
    exact ⟨F'', hp', fun i => (he i).trans (he' i)⟩

end LinearArboricity
