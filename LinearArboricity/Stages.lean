import LinearArboricity.SwitchesAndStages
import LinearArboricity.DenseFourFinish

/-! The two large-degree assertions now follow from the execution of the
stages. The dense extension and the single-edge list theorem have proofs. -/

namespace LinearArboricity

universe u

theorem large_degree_of_stages (run : Cycles.RunStages.{u}) :
    RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  conditional_main Dense.Template.template_layouts
    Cycles.list_theorem (Cycles.regular_of_run run)

end LinearArboricity
