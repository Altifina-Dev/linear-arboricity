import LinearArboricity.FullBuildFinal
import LinearArboricity.FullScopeStage
import LinearArboricity.FullBindMain
import LinearArboricity.FullPrimeFinal
import LinearArboricity.FullDetachFinal

/-! Detachable edges in the two exterior theorems. The constants
are chosen before the degree and order of the input graph. -/

namespace LinearArboricity

universe u

/-- Keep the same intermediate groups through the terminal split,
then project the conclusion onto the data needed by the next stage. -/
theorem Sockets.complete_via_division : Sockets.CompleteMain.{u} := by
  intro V _ _ b params σ u₀ δ Y _ hδ hready hclear i s A ha
  obtain ⟨_,_,_,_,_,_,_,p,R,_,_,_,c,F,_,exit,hF,_,_⟩ :=
    Channel.main_division (i := i) params s ha (hδ i) (hready i) (hclear i)
  exact ⟨c,exit,F,hF.toDistribution,hF.separate,hF.fits⟩

/-- The regular construction of §§7–12 with designated ends and classes. -/
theorem marked_construction : Cycles.Detach.RegularConstruction.{u} :=
  Sockets.regular Sockets.complete_via_division Payment.Prime.Marked.splits

/-- Theorem 4.2 of v44. Every cycle outside the receiver has its own list. -/
theorem coloring_with_lists : Cycles.Detach.ListHostTheorem.{u} :=
  Cycles.Detach.list_host_of_regular marked_construction

/-- Theorem 2.1 of v44. Replacements within a class have distinct colors. -/
theorem coloring_without_clusters : Cycles.Detach.ExteriorTheorem.{u} :=
  Cycles.Detach.exterior_of_list_host coloring_with_lists

end LinearArboricity
