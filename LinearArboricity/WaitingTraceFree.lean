import LinearArboricity.WaitingRaw

/-! Lift a bound on the number of signs on a monochromatic path to
the block hypothesis of the trace lemma. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sequence Directions Board

variable {V F E A : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {B : Board G F} {l m i j t N : ℕ} {x : F → Bool} {c : Bool}

lemma segment_edge (P : Sequence G) (i j k : ℕ) (h : j ≤ P.len) :
    (P.segment i j h).edge k = P.edge (i+k) := rfl

lemma segment_run (hx : B.runs x c P P.len) (h : i+l ≤ P.len) :
    B.runs x c (P.segment i (i+l) h) (P.segment i (i+l) h).len := by
  intro k hk
  change k < i+l-i at hk
  rw [Board.label,segment_edge]
  exact hx _ (by omega)

lemma segment_labels (B : Board G F) (P : Sequence G) (i l : ℕ) (h : i+l ≤ P.len) :
    chunk (B.label P) i l = seen (B.label (P.segment i (i+l) h)) l := by
  ext f
  constructor
  · intro hf
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
    refine mem_image.mpr ⟨j-i,mem_range.mpr (by omega),?_⟩
    rw [Board.label,Board.label,segment_edge,show i+(j-i)=j by omega]
  · intro hf
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    have := mem_range.mp hj
    exact mem_image.mpr ⟨i+j,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩

lemma of_block (h : ∀ P : Sequence G, P.len = l → ∀ x c, B.runs x c P P.len →
    3*t < (seen (B.label P) l).card) : Many B l t N := by
  intro P _ _ x c hx j hj
  rw [segment_labels B P j l hj]
  exact h _ (show j+l-j=l by omega) x c (segment_run hx hj)

lemma Raw.free (R : Raw B E A l m) (hg : Girth G (17*l)) (hl : 2 < l)
    (ht : 3*t < l)
    (hu : ∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, B.sign e = B.sign e' → R.id e = R.id e') :
    Many B l t N := by
  apply of_block
  intro P h x c hx
  have he : Set.InjOn (B.label P) ↑(range l) := by
    intro i hi j hj he
    have hi := (mem_range.mp hi).trans_eq h.symm
    have hj := (mem_range.mp hj).trans_eq h.symm
    exact R.injective hg h.le (h.symm ▸ hl) hx hi hj
      (hu _ (P.adj i hi) _ (P.adj j hj) he)
  rw [seen,card_image_of_injOn he,card_range]
  exact ht

end LinearArboricity.Terminal.Trace
