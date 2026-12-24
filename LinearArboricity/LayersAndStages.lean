import LinearArboricity.ChoiceFinal
import LinearArboricity.DenseLabeled
import LinearArboricity.BodyPrepared

/-! The single-edge version of Theorem 4.1 is now unconditional.
The remaining targets here are in §5 and §§8–12. -/

namespace LinearArboricity

universe u

theorem large_degree_of_layers_and_stages
    (layers : Dense.Template.BalancedAdjustment.{u})
    (stages : Cycles.BuildFromBodies.{u}) :
    RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  conditional_main (Dense.Template.layouts_of_balanced layers)
    Cycles.list_theorem (Cycles.regular_of_stages (Cycles.stages_of_bodies stages))

end LinearArboricity
