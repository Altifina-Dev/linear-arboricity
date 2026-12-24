import LinearArboricity.RoundActivation
import LinearArboricity.WaitingHalveAll
import LinearArboricity.PaymentEndStages

/-! Join the ordinary and remainder stages. All scale assumptions
on a stage are supplied by the initial parameter choice. -/

namespace LinearArboricity

universe u

namespace Payment.Endgame

theorem prepared {V : Type u} [Fintype V] {b : Setup V} (params : Parameters b) :
    Prepared b := by
  intro i s A ha
  obtain ⟨D,r,z,I,U,_,_,p,h,he,hz,hg,hc⟩ :=
    Channel.RoundBoard.activation (i := i) s ha params.walk
  exact ⟨D,⌊Scale.L2 b.d^25⌋₊,p.supply params h he hz hg hc⟩

theorem preparations : Preparations.{u} := by
  intro θ ρ _ _ _ _
  refine ⟨100000,1,le_rfl,fun _ _ => ⟨0,?_⟩⟩
  intro V _ _ b _ _ _ _ _ params
  exact prepared params

end Payment.Endgame

/-- All stages of the regular construction in §§7–12 of v44. -/
theorem run_stages : Cycles.RunStages.{u} :=
  Payment.Endgame.execution Payment.Endgame.preparations

/-- Theorem 1.2 and its consequence for all sufficiently large maximum degrees. -/
theorem linear_arboricity : RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  large_degree_of_stages run_stages

end LinearArboricity
