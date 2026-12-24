import LinearArboricity.Parameters
import LinearArboricity.ClusterSelection

/-!
The precise role of the two remaining inputs to §2.4.
Theorems in this file take these as arguments. Neither is asserted as an axiom.
-/

open Finset Real
open scoped Classical

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d q : ℕ}
    {η θ γ ρ : ℝ} {S : Finset (Finset V × Finset V)}

open Cluster in
/-- Output of Step 1, for any numerical star threshold as a function of the scale s. -/
def SelectedAtClusters (G : SimpleGraph V) (S : Finset (Finset V × Finset V))
    (d : ℕ) (θ : ℝ) (threshold : ℕ → ℝ) : Prop :=
  ∀ U K, (U, K) ∈ S → 0 < demand G d (S.image Prod.fst) U →
    ∃ D s, Block G (free S) K D d (demand G d (S.image Prod.fst) U) s θ ∧
      (demand G d (S.image Prod.fst) U ≤ (stars G (free S) D (threshold s)).card ∨
       ∃ M, Selected G (free S) D M d s θ (threshold s))

/-- The subgraph with precisely the edges that meet W. -/
noncomputable def exterior (G : SimpleGraph V) (S : Finset (Finset V × Finset V)) :
    SimpleGraph V := outsideClusters G {(S.image Prod.fst).biUnion id}

/-- Exactly the conditions on the colors at the end of Step 4. -/
def ExteriorReady (G : SimpleGraph V) (S : Finset (Finset V × Finset V))
    (d q : ℕ) (γ : ℝ) : Prop :=
  ∃ F : Fin q → SimpleGraph V, Partitions (exterior G S) F ∧
    ∀ U ∈ S.image Prod.fst, CrossProgress G (exterior G S) F U d (γ * d)

/-- The extension theorem is used only after all intercluster edges are colored. -/
theorem finish_regular (h : Parameters θ γ ρ) (hr : G.IsRegularOfDegree d)
    (hd : 0 < d) (hg : 1 ≤ γ * d) (hq : d + 1 = 2 * q)
    (heta : 2 * θ ≤ η) (hs : Cluster.Selection G d θ (θ / 2) ρ S)
    (hready : ExteriorReady G S d q γ) (hext : SingleClusterExtension V d q η) :
    HasPartition G q := by
  obtain ⟨F, hp, hc⟩ := hready
  have ht : γ * d + 1 ≤ η * d := by
    have hm : 2 * γ ≤ η := by linarith only [heta, h.gamma]
    linarith only [hg, mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg d)]
  have hu : ∀ U ∈ S.image Prod.fst, ClusterRequirements G U d η := by
    intro U hU
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hU
    exact (hs.part P hP).requirements h hr hd heta
  have hb : ∀ U ∈ S.image Prod.fst, CrossBudget G U d q (γ * d) := by
    intro U hU
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hU
    exact (hs.part P hP).budget_for_crossing h hr hg hq
  obtain ⟨F', hF', _⟩ := finish_step5 hext hs.project_disjoint hu
    (lt_of_lt_of_le one_pos hg) ht hb hp hc
  exact ⟨F', hF'⟩

/-- The unresolved input from Theorem 2.2, only for nonempty vertex types. -/
def DenseExtension : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 / 10 ∧ ∃ D : ℕ, ∀ k : ℕ, D ≤ 2 * k + 1 →
    ∀ (V : Type u) [Fintype V] [Nonempty V],
      SingleClusterExtension V (2 * k + 1) (k + 1) η

/-- Steps 2–4, including the application of the exterior coloring theorem.
The threshold can be picked before seeing the graph. -/
def PrepareExterior : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 / 20 →
    ∃ γ ρ : ℝ, Parameters θ γ ρ ∧ ∃ D : ℕ, ∀ k : ℕ, D ≤ 2 * k + 1 →
      ∃ threshold : ℕ → ℝ,
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
        G.IsRegularOfDegree (2 * k + 1) →
        ∀ S, Cluster.Selection G (2 * k + 1) θ (θ / 2) ρ S →
        SelectedAtClusters G S (2 * k + 1) θ threshold →
        ExteriorReady G S (2 * k + 1) (k + 1) γ

theorem odd_of_inputs (hD : DenseExtension.{u}) (hP : PrepareExterior.{u}) :
    ∃ D, OddUpper.{u} D := by
  obtain ⟨η, hη, hη', A, hA⟩ := hD
  let θ := η / 2
  have ht : 0 < θ := by unfold θ; linarith
  have ht' : θ < 1 / 20 := by unfold θ; linarith
  obtain ⟨γ, ρ, h, B, hB⟩ := hP θ ht ht'
  obtain ⟨C, hC⟩ := exists_nat_gt (1 / γ)
  refine ⟨max (max A B) C, ?_⟩
  intro k hk V fV nV G hr
  obtain ⟨⟨ha, hb⟩, hc⟩ := (max_le_iff.mp hk).imp_left max_le_iff.mp
  have hd : 0 < 2 * k + 1 := Nat.succ_pos _
  have hg : 1 ≤ γ * ((2 * k + 1 : ℕ) : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ h.positive]
    exact hC.le.trans (by exact_mod_cast hc)
  obtain ⟨S, hs⟩ := h.choose_clusters hr hd
  obtain ⟨threshold, hprep⟩ := hB k hb
  have hsel : SelectedAtClusters G S (2 * k + 1) θ threshold := by
    intro U K hU hpos
    exact hs.step_one hr hd ht (by linarith only [ht'])
      (by linarith only [h.small, h.gamma, h.positive]) threshold hU hpos
  exact finish_regular h hr hd hg (by omega) (by unfold θ; linarith) hs
    (hprep G hr S hs hsel) (hA k ha V)

/-- Conditional conclusion only. The two premises are the unproved parts of v44. -/
theorem reduction (hD : DenseExtension.{u}) (hP : PrepareExterior.{u}) :
    RegularEquality.{u} ∧ LargeMaximumDegree.{u} := by
  obtain ⟨D, h⟩ := odd_of_inputs hD hP
  exact ⟨h.regularEquality, h.largeMaximumDegree⟩

end LinearArboricity
