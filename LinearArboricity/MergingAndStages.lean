import LinearArboricity.InterchangesAndStages
import LinearArboricity.DenseDegrees
import LinearArboricity.CoarseChain

/-! Composition through the complete chain of coarse splits. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity

universe u

namespace Cycles

def CoarseChoices {V : Type u} [Fintype V] (G B N H : SimpleGraph V) (X U : Finset V)
    (q d K : ℕ) (a : V → V → ℕ) (ks : List ℕ) (r : ℕ) : Prop :=
  ∀ {C J : Type u} [Fintype C] [Fintype J] (μ : J → V → ℝ) (w : J → ℝ),
    Protect.Measures μ w K d → ∀ (cat : Finset V → V → V → C) (m : ℝ),
      0 < m → m ≤ Scale.L2 d ^ 2 →
        ∃ o, Splitting.Chain G H U d m a o cat μ w B N X 0 q ks r
          (Splitting.edgeList (G \ (B ⊔ N))) (Splitting.kernelSet H U)

def BuildFromCoarse : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1 / 10 → 0 < ρ → ρ < 1 / 10 →
    ∃ D K : ℕ, ∀ q d : ℕ, D ≤ d → Pool.Large d → Transfer.Large K d →
      Splitting.LargeWalk d → d = 2 * q + 1 →
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) (A : Finset (Finset V)),
      G.IsRegularOfDegree d → ExteriorFamily A d →
      ∀ B N X, Cover.Initial G A d B N X → ∀ P H, Body.Prepared G B N H P d ρ θ →
      Potential.Start H d →
      ∀ U a f, Splitting.Opening G B N H X U q d a f →
      ∀ ks r, ks ≠ [] → Stage.Schedule (Stage.minimum d) q ks r →
        CoarseChoices G B N H X U q d K a ks r →
        (∀ W : Finset V,
          ∃ (last : Fin ks.length) (Q : Fin ks.length → SimpleGraph V → SimpleGraph V),
            last.val + 1 = ks.length ∧
              Pool.Pools P d W (Pool.time (Scale.tau d) r ks) last Q) →
        StageOutput G A q d θ B N X ks r

theorem opening_of_coarse (build : BuildFromCoarse.{u}) : BuildFromOpening.{u} := by
  intro θ ρ ht ht' hp hp'
  obtain ⟨D,K,hD⟩ := build θ ρ ht ht' hp hp'
  refine ⟨D,K,?_⟩
  intro q d hd p t hw he V fV nV G A hg ha B N X hi P H b hs U a f h ks r hn sched
  have hh : H ≤ G \ (B ⊔ N) := by rw [b.bundle.cover]; exact le_sup_left
  apply hD q d hd p t hw he G A hg ha B N X hi P H b hs U a f h ks r hn sched
  intro C J _ _ μ w hμ cat m hm hm'
  exact Splitting.coarse_groups hg hi hh h t hw p he hm hm' sched hμ cat

end Cycles

theorem large_degree_of_merging_and_stages
    (correction : Dense.Template.ComponentMerging.{u})
    (stages : Cycles.BuildFromCoarse.{u}) :
    RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  large_degree_of_interchanges_and_stages
    (Dense.Template.interchanges_of_merging correction) (Cycles.opening_of_coarse stages)

end LinearArboricity
