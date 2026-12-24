import LinearArboricity.ClusterStepThree
import LinearArboricity.ClusterMax

/-!
# Deduction of the main result from the two supporting theorems

Steps 2 to 4 of §2.4 use Theorem 2.1 with the set of detachable edges empty.
Choose γ and ρ before the degree and the graph. The receiver deals with the
clusters selected in Step 1, and the star recolorings finish the others.
-/

open scoped Classical
open Finset Real

namespace LinearArboricity

universe u

namespace Cluster

theorem choose_scales {θ : ℝ} (hθ : 0 < θ) (ht : θ < 1 / 20) :
    ∃ γ ρ : ℝ, Parameters θ γ ρ ∧ ρ < 1 / 10 ∧ 2000000 * γ ≤ θ ^ 2 ∧
      ∃ D : ℕ, ∀ d ≥ D, Scales θ γ ρ d := by
  let γ := θ ^ 2 / 2000000
  let ρ := (γ ^ 4 / 100) ^ 2
  have hg : 0 < γ := by unfold γ; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hγ : γ ≤ θ := by
    unfold γ
    nlinarith only [ht, hθ]
  have h4 : γ ^ 4 ≤ γ := by
    simpa using pow_le_pow_of_le_one hg.le (by linarith only [hγ, ht] : γ ≤ 1) (by decide : 1 ≤ 4)
  have he : √ρ = γ ^ 4 / 100 := Real.sqrt_sq (by positivity)
  have hpar : Parameters θ γ ρ :=
    ⟨ht.le, hγ, hg, hρ, by linarith only [he, h4]⟩
  have hr : ρ < 1 / 10 := by
    nlinarith only [hpar.rho_bound, hθ, ht]
  obtain ⟨D, hd⟩ := eventually_large hθ hg
  refine ⟨γ, ρ, hpar, hr, ?_, D, fun d h ↦ ⟨hd d h, ?_, hθ, hg, hγ.trans ht.le, hr.le, ?_⟩⟩
  · unfold γ
    linarith
  · linarith only [ht]
  · linarith only [he, sqrt_nonneg ρ]

theorem steps_two_to_four {V : Type u} [Fintype V] {G : SimpleGraph V}
    {d q : ℕ} {θ γ ρ : ℝ} {S : Finset (Pair V)}
    (h : Scales θ γ ρ d) (hg : 2000000 * γ ≤ θ ^ 2)
    (hs : Selection G d θ (θ / 2) ρ S) (hreg : G.IsRegularOfDegree d)
    (hq : d + 1 = 2 * q) (hcolor : ExteriorColoring V d q θ ρ)
    (hsel : SelectedAtClusters G S d θ (threshold d γ)) : ExteriorReady G S d q γ := by
  obtain ⟨D, s, M, R, F, r, c⟩ := step_two h hs hreg hcolor hsel
  obtain ⟨B, a, hst, hfix, hb⟩ := maximal_exchanges c h hs
  obtain ⟨B', hp, hr, hkeep⟩ := step_three a h hs hg hst hb
  exact finish_step4 c h hs hreg hq hp hr
    (fun P hP hn ↦ (hkeep P hP hn).trans (hfix P hP hn))

end Cluster

/-- All the changes to the exterior coloring in §2.4 are derived here.
The existence of the initial coloring remains the input from Theorem 2.1. -/
theorem prepare_exterior (hcolor : ExteriorColoringTheorem.{u}) : PrepareExterior.{u} := by
  intro θ hθ ht
  obtain ⟨γ, ρ, hp, hr, hg, A, ha⟩ := Cluster.choose_scales hθ ht
  obtain ⟨B, hb⟩ := hcolor θ ρ hθ (by linarith only [ht]) hp.rho hr
  refine ⟨γ, ρ, hp, max A B, fun k hk ↦ ⟨Cluster.threshold (2 * k + 1) γ, ?_⟩⟩
  intro V _ _ G hreg S hs hsel
  obtain ⟨hkA, hkB⟩ := max_le_iff.mp hk
  exact Cluster.steps_two_to_four (ha _ hkA) hg hs hreg (by omega) (hb k hkB V) hsel

/-- The two supporting theorems suffice for the large-degree conclusions of
v44. Both are explicit premises of this deduction. -/
theorem reduction_of_supporting_theorems (hext : ExteriorColoringTheorem.{u})
    (hdense : DenseExtension.{u}) : RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  reduction hdense (prepare_exterior hext)

end LinearArboricity
