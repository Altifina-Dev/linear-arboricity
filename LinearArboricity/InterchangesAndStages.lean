import LinearArboricity.RequestsAndStages
import LinearArboricity.DenseInterchanges
import LinearArboricity.PacketOpening

/-! Reduction with the orientation, the initial kernel packet, the
sparse ranks and the numerical conditions for the two experiments. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity

universe u

namespace Cycles

def BuildFromOpening : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1 / 10 → 0 < ρ → ρ < 1 / 10 →
    ∃ D K : ℕ, ∀ q d : ℕ, D ≤ d → Pool.Large d → Transfer.Large K d →
      Splitting.LargeWalk d → d = 2 * q + 1 →
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) (A : Finset (Finset V)),
      G.IsRegularOfDegree d → ExteriorFamily A d →
      ∀ B N X, Cover.Initial G A d B N X → ∀ P H, Body.Prepared G B N H P d ρ θ →
      Potential.Start H d →
      ∀ U a f, Splitting.Opening G B N H X U q d a f →
      ∀ ks r, ks ≠ [] → Stage.Schedule (Stage.minimum d) q ks r →
        (∀ W : Finset V,
          ∃ (last : Fin ks.length) (Q : Fin ks.length → SimpleGraph V → SimpleGraph V),
            last.val + 1 = ks.length ∧
              Pool.Pools P d W (Pool.time (Scale.tau d) r ks) last Q) →
        StageOutput G A q d θ B N X ks r

theorem start_of_opening (build : BuildFromOpening.{u}) : BuildFromStart.{u} := by
  intro θ ρ ht ht' hp hp'
  obtain ⟨A,K,hA⟩ := build θ ρ ht ht' hp hp'
  obtain ⟨B,hB⟩ := Transfer.eventually_large K
  obtain ⟨C,hC⟩ := Scale.eventually_growth (40 * (20 * Transfer.r0 + 1000))
  refine ⟨max A (max B C),?_⟩
  intro q d hd p he V fV nV G U hg ha F N X hi P H b hs
  obtain ⟨ha',hbc⟩ := max_le_iff.mp hd
  obtain ⟨hb',hc'⟩ := max_le_iff.mp hbc
  obtain ⟨T,a,r,h⟩ := Splitting.opening hg hi b p (hB _ hb') he hs
  exact hA q d ha' p (hB _ hb') (hC _ hc') he G U hg ha F N X hi P H b hs T a r h

end Cycles

theorem large_degree_of_interchanges_and_stages
    (correction : Dense.Template.Interchanges.{u})
    (stages : Cycles.BuildFromOpening.{u}) :
    RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  conditional_main (Dense.Template.layouts_of_interchanges correction)
    Cycles.list_theorem (Cycles.regular_of_stages
      (Cycles.stages_of_bodies (Cycles.bodies_of_start (Cycles.start_of_opening stages))))

end LinearArboricity
