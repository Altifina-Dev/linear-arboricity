import LinearArboricity.ChoicePool
import LinearArboricity.ChoiceScale
import LinearArboricity.Reduction

/-! Theorem 4.1 for single-edge paths, conditional on the corresponding
special case of Lemma 6.1. All thresholds are independent of the graph. -/

open scoped Classical
open Finset SimpleGraph Real

namespace LinearArboricity.Cycles

universe u

theorem list_theorem_of_rank_matching (rank : RankMatching.{u}) : ListTheorem.{u} := by
  intro α ha ha'
  let τ := α / 20
  let κ := (τ / 200)^2
  have ht : 0 < τ := by unfold τ; positivity
  have hp : 0 < κ := by unfold κ; positivity
  obtain ⟨H, hrank⟩ := rank
  obtain ⟨D, hD⟩ := choice_scale (H := H) ht hp
  refine ⟨D, fun b hb V fV nV n M L l ↦ ?_⟩
  obtain ⟨k, h, μ, c⟩ := hD b hb
  obtain ⟨A, T, U, r⟩ := l.reserve_two ha ha' rfl c.size c.tail
  have hd := r.rank_data l ha ha' c.positive c.weight c.degree c.occurs
  obtain ⟨S, B, p, hm⟩ := hrank h μ c.large c.lower c.upper V n M A _ _ _ _ hd
  refine p.complete l r ?_ ?_
  · intro j
    have hg : (0 : ℝ) < (L j).edgeFinset.card :=
      (show 0 < 2 * μ from by have := c.positive; positivity).trans_le
        (c.weight.trans (l.lower j))
    exact_mod_cast (mul_pos hp hg).trans_le (r.saved j)
  · intro x
    exact (r.spare_load l c.precision c.levels hp (fun z i ↦ hm (z, i)) x).trans c.spare

end LinearArboricity.Cycles
