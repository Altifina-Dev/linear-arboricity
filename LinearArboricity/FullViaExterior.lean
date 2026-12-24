import LinearArboricity.FullExterior
import LinearArboricity.FullDenseExtension
import LinearArboricity.Steps

/-! The two theorems of §2 imply both conclusions of §1. To
recover the ordinary exterior theorem take the empty marked graph. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity

universe u

open Cycles.Detach

theorem no_marks (h : ExteriorTheorem.{u}) : ExteriorColoringTheorem.{u} := by
  intro θ ρ ht ht' hp hp'
  obtain ⟨ε,hε,D,build⟩ := h θ ρ ht ht' hp hp'
  refine ⟨D,?_⟩
  intro k hd V _ _ G A hg hs ha
  let x (e : Sym2 V) := e.out.1
  have hm : Marked G ⊥ x id (2*k+1) ε := by
    have hz (p : Sym2 V → Prop) [DecidablePred p] (i : Fintype ((⊥ : SimpleGraph V).edgeSet)) :
        (((@SimpleGraph.edgeFinset V ⊥ i).filter p).card : ℝ) ≤
          ε * (↑(2*k+1:ℕ):ℝ) := by
      have hh : (@SimpleGraph.edgeFinset V ⊥ i) = ∅ := by ext; simp
      rw [hh,filter_empty,card_empty,Nat.cast_zero]
      exact mul_nonneg hε.le (Nat.cast_nonneg _)
    refine ⟨bot_le,by simp,?_,?_⟩
    · intro v
      exact @hz _ _ _
    · intro c
      exact @hz _ _ _
  obtain ⟨R,F,r,hh⟩ := build k hd G ⊥ x id A ⟨hg,hs,ha,hm⟩
  have hsub : G ≤ (graph G R x).comap (old (Edge R)) := by
    intro a b hab
    exact ⟨hab,fun hr => hh.subset hr⟩
  exact ⟨_,r,hh.partition.restrict _ hsub,
    receiver_restrict G (old (Edge R)) (F r) hh.receiver⟩

/-- Theorem 1.2 and the general upper bound, via the full Theorem 2.1. -/
theorem via_exterior : RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  reduction_of_supporting_theorems (no_marks coloring_without_clusters) Dense.extension

end LinearArboricity
