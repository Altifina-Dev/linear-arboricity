import LinearArboricity.ChoiceReduction
import LinearArboricity.Construction
import LinearArboricity.DensePrepared

/-! Remaining inputs for v44 after the initial receiver, the stage
schedule, the complete template and the final load estimate. -/

namespace LinearArboricity

universe u

theorem reduction_v44 (layers : Dense.Template.LayerAdjustment.{u})
    (ranks : Cycles.RankRestriction.{u}) (rounds : Cycles.Nibble.OneRound.{u})
    (stages : Cycles.BuildStages.{u}) : RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  conditional_main (Dense.Template.layouts_of_adjustment layers)
    (Cycles.list_theorem_of_rounds ranks rounds) (Cycles.regular_of_stages stages)

end LinearArboricity
