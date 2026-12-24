import LinearArboricity.FullExactRegular
import LinearArboricity.FullViaExterior

/-! The strict path exclusion in §11 throughout the marked construction
and the deductions of Theorems 4.2, 2.1 and 1.2. The parameterized
version permits any main division satisfying the same specification. -/

namespace LinearArboricity

universe u

/-- All marked stages use the first matching on the manuscript labels. -/
theorem marked_construction_exact_of (main : Sockets.CompleteMain.{u}) :
    Cycles.Detach.RegularConstruction.{u} :=
  Sockets.regular_exact main Payment.Prime.Marked.splits

theorem coloring_with_lists_exact_of (main : Sockets.CompleteMain.{u}) :
    Cycles.Detach.ListHostTheorem.{u} :=
  Cycles.Detach.list_host_of_regular (marked_construction_exact_of main)

theorem coloring_without_clusters_exact_of (main : Sockets.CompleteMain.{u}) :
    Cycles.Detach.ExteriorTheorem.{u} :=
  Cycles.Detach.exterior_of_list_host (coloring_with_lists_exact_of main)

theorem via_exterior_exact_of (main : Sockets.CompleteMain.{u}) :
    RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  reduction_of_supporting_theorems (no_marks (coloring_without_clusters_exact_of main))
    Dense.extension

/-- The regular construction with the actual division into groups. -/
theorem marked_construction_exact : Cycles.Detach.RegularConstruction.{u} :=
  marked_construction_exact_of Sockets.complete_via_division

/-- Theorem 4.2, including the designated edges and the cycle lists. -/
theorem coloring_with_lists_exact : Cycles.Detach.ListHostTheorem.{u} :=
  coloring_with_lists_exact_of Sockets.complete_via_division

/-- Theorem 2.1, with distinct replacement colors inside each class. -/
theorem coloring_without_clusters_exact : Cycles.Detach.ExteriorTheorem.{u} :=
  coloring_without_clusters_exact_of Sockets.complete_via_division

/-- Theorem 1.2 and the general large maximum degree bound. -/
theorem via_exterior_exact : RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  via_exterior_exact_of Sockets.complete_via_division

end LinearArboricity
