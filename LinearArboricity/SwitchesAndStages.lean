import LinearArboricity.HistoryStart
import LinearArboricity.DenseMergeStage

/-! Composition through §5.4 and the end of the coarse phase. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity

universe u

namespace Cycles

def RunStages : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1 / 10 → 0 < ρ → ρ < 1 / 10 →
    ∃ D K : ℕ, ∀ q d : ℕ, D ≤ d → Pool.Large d → Transfer.Large K d →
      Splitting.LargeWalk d → d = 2 * q + 1 →
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) (A : Finset (Finset V)),
      G.IsRegularOfDegree d → ExteriorFamily A d →
      ∀ B N X, Cover.Initial G A d B N X → ∀ P H, Body.Prepared G B N H P d ρ θ →
      Potential.Start H d →
      ∀ U a f, Splitting.Opening G B N H X U q d a f →
      ∀ ks r, ks ≠ [] → Stage.Schedule (Stage.minimum d) q ks r →
        ∀ o L M Z R F, Splitting.ReadyGroups G B N H A P U X q d ks r a f o L M Z R F →
        ∀ (last : Fin ks.length) (Q : Fin ks.length → SimpleGraph V → SimpleGraph V),
          last.val + 1 = ks.length →
          Pool.Pools P d Z (Pool.time (Scale.tau d) r ks) last Q →
          StageOutput G A q d θ B N X ks r

theorem coarse_of_run (run : RunStages.{u}) : BuildFromCoarse.{u} := by
  intro θ ρ ht ht' hp hp'
  obtain ⟨D,K,hD⟩ := run θ ρ ht ht' hp hp'
  obtain ⟨I,hI⟩ := Sampling.large_eventually ht
  obtain ⟨J,hJ⟩ := Transfer.eventually_large K
  refine ⟨max D (max I J),4,?_⟩
  intro q d hd p t hw he V fV nV G A hg ha B N X hi P H b hs U a f h ks r hn sched hcoarse pools
  obtain ⟨hd,hij⟩ := max_le_iff.mp hd
  obtain ⟨hi',hj⟩ := max_le_iff.mp hij
  obtain ⟨o,L,M,Z,R,F,e⟩ := Splitting.ready_groups (hI d hi') t he ha hi b sched hcoarse f
  obtain ⟨last,Q,hl,hQ⟩ := pools Z
  exact hD q d hd p (hJ d hj) hw he G A hg ha B N X hi P H b hs U a f h ks r hn sched
    o L M Z R F e last Q hl hQ

theorem regular_of_run (run : RunStages.{u}) : RegularConstruction.{u} :=
  regular_of_stages (stages_of_bodies (bodies_of_start
    (start_of_opening (opening_of_coarse (coarse_of_run run)))))

end Cycles

theorem large_degree_of_switches_and_stages (switches : Dense.Template.FourSwitches.{u})
    (run : Cycles.RunStages.{u}) : RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  conditional_main (Dense.Template.layouts_of_four switches)
    Cycles.list_theorem (Cycles.regular_of_run run)

end LinearArboricity
