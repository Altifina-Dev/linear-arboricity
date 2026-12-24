import LinearArboricity.FullProbCuts
import LinearArboricity.CutTransferDirectedHamilton

/-! The directed Hamilton lemma with the same cut-ratio convention
as in Lemma 3.10. A binary relation allows loops and opposite arcs
but gives no multiplicity to a repeated arc. -/

open Finset Real Equiv
open scoped Classical

namespace LinearArboricity.FullWire

open Cut FullProb

/-- Lemma 11.1. The permutation has one orbit on the vertex set. -/
theorem directed_hamilton {U : Type*} [Fintype U] (E : U → U → Prop) {ζ Δ : ℝ}
    (hn : exp 1000000 ≤ (Fintype.card U:ℝ)) (hz : log (Fintype.card U) ≤ ζ)
    (ht : ζ^6000 ≤ Δ)
    (hi : ∀ v, Δ * (1-1/ζ^4) ≤ ((univ.filter fun u => E u v).card:ℝ) ∧
      ((univ.filter fun u => E u v).card:ℝ) ≤ Δ * (1+1/ζ^4))
    (ho : ∀ u, Δ * (1-1/ζ^4) ≤ ((univ.filter fun v => E u v).card:ℝ) ∧
      ((univ.filter fun v => E u v).card:ℝ) ≤ Δ * (1+1/ζ^4))
    (hc : CutRatio (arcs E) (unitSide U) (unitSide U) (ζ ^ (-(1:ℝ)/3) * Δ)) :
    ∃ p : Perm U, (∀ x, E x (p x)) ∧ ∀ x y, ∃ n : ℕ, (p^n) x = y := by
  have hw (u v) : 0 ≤ arcs E u v := by unfold arcs; split <;> simp
  exact Cut.directed_hamilton hn hz ht hi ho ((cut_ratio_iff hw).mp hc)

end LinearArboricity.FullWire
