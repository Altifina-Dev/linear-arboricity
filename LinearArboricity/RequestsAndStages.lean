import LinearArboricity.LayersAndStages
import LinearArboricity.DenseEffect
import LinearArboricity.StartPotential

/-! The two remaining constructions after setting the initial potential.
The blocked set is chosen during the execution of the stages. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity

universe u

namespace Cycles

def BuildFromStart : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1 / 10 → 0 < ρ → ρ < 1 / 10 →
    ∃ D : ℕ, ∀ q d : ℕ, D ≤ d → Pool.Large d → d = 2 * q + 1 →
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) (A : Finset (Finset V)),
      G.IsRegularOfDegree d → ExteriorFamily A d →
      ∀ B N X, Cover.Initial G A d B N X → ∀ P H, Body.Prepared G B N H P d ρ θ →
      Potential.Start H d →
      ∀ ks r, ks ≠ [] → Stage.Schedule (Stage.minimum d) q ks r →
        (∀ W : Finset V,
          ∃ (last : Fin ks.length) (Q : Fin ks.length → SimpleGraph V → SimpleGraph V),
            last.val + 1 = ks.length ∧
              Pool.Pools P d W (Pool.time (Scale.tau d) r ks) last Q) →
        StageOutput G A q d θ B N X ks r

theorem bodies_of_start (build : BuildFromStart.{u}) : BuildFromBodies.{u} := by
  intro θ ρ ht ht' hp hp'
  obtain ⟨A,hA⟩ := Pool.eventually_large
  obtain ⟨B,hB⟩ := build θ ρ ht ht' hp hp'
  refine ⟨max A B, ?_⟩
  intro q d hd he V fV nV G U hg ha F N X hi P H b ks r hn hs
  obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp hd
  have h := hA d hd₁
  exact hB q d hd₂ h he G U hg ha F N X hi P H b (Potential.start h hg b)
    ks r hn hs (Pool.exists_pools h hs he hn b.bundle.family b.bounded)

end Cycles

theorem large_degree_of_requests_and_stages
    (correction : Dense.Template.RequestCorrection.{u})
    (stages : Cycles.BuildFromStart.{u}) :
    RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  conditional_main (Dense.Template.layouts_of_requests correction)
    Cycles.list_theorem (Cycles.regular_of_stages
      (Cycles.stages_of_bodies (Cycles.bodies_of_start stages)))

end LinearArboricity
