import LinearArboricity.CutTransferConnect
import LinearArboricity.CutTransferComplete

/-! Disjoint directed paths with prescribed endpoints and prescribed internal layers. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] {E : U → U → Prop} {S : Finset U}
    {ζ t : ℝ} {D : Finset (Finset U)} {n : ℕ} {x y : I → U}
    {A B : List (Finset U)}

theorem ArcHypotheses.connect [Nonempty U] (h : ArcHypotheses E ζ t) (hm : Mixing ζ)
    (hn : ⌊(Fintype.card U : ℝ) / ζ^15⌋₊ ≤ n) (hsize : n ≤ Fintype.card U)
    (hc : ∀ T ∈ D, T.card = n)
    (hin : ∀ T ∈ D, GoodLayer E (ζ^50) t (1/ζ^4) (n/(Fintype.card U : ℝ)) T)
    (hout : ∀ T ∈ D, GoodLayer (fun v u ↦ E u v) (ζ^50) t (1/ζ^4)
      (n/(Fintype.card U : ℝ)) T)
    (hd : ∀ T ∈ D, Disjoint S T)
    (hs : FewStarts E S t ζ) (hs' : FewStarts (fun v u ↦ E u v) S t ζ)
    (ends : Ends S x y) (ha : Admissible D ζ A) (hb : Admissible D ζ B)
    (L : I → List (Finset U)) (hl : ∀ i, L i = A ∨ L i = B) :
    ∃ P : I → List U, Complete E x y L P := by
  obtain ⟨hn', hl', hw⟩ := h.width hn
  have d := h.connection_layers hn' hl' hc hin hout
  have hp := h.pos
  have ht := h.start.matrix.time
  obtain ⟨P, hP, hQ⟩ := d.connect hm ((Nat.cast_le.mpr hsize).trans h.card)
    (by positivity) hm.collision (hs.bound ends.start ends.left hp hw ht)
    (hs'.bound ends.finish ends.right hp hw ht) ha hb L hl (norm_edge (E := E))
  refine ⟨P, ends.complete hd ?_ hP hQ⟩
  intro i
  rcases hl i with hi | hi
  · rw [hi]
    exact ha.rows
  · rw [hi]
    exact hb.rows

end LinearArboricity.Cut
