import LinearArboricity.ChoiceRun
import LinearArboricity.ChoiceRestrict

/-!
# Single-edge version of Theorem 4.1

The rank restriction and the matching round give a partial packing.
The reserved paths complete the list choice without creating a cycle.
-/

namespace LinearArboricity.Cycles

universe u

theorem rank_matching : RankMatching.{u} :=
  rank_matching_of_rounds rank_restriction Nibble.one_round

theorem list_theorem : ListTheorem.{u} :=
  list_theorem_of_rank_matching rank_matching

end LinearArboricity.Cycles
