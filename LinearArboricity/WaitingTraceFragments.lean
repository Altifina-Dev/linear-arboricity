import LinearArboricity.WaitingTraceFree

/-! Fragment bounds sufficient for the tracing experiment. The
ordinary graph has vertex type W. Raw edges keep their distinct
identifiers even when the remaining exceptional edges are parallel. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sequence Directions Board

variable {V F E A I W J : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {B : Board G F} {l m t N b c h : ℕ} {R : Raw B E A l m}

structure Fragments (R : Raw B E A l m) (H : SimpleGraph W) (I J : Type*)
    (b c h : ℕ) where
  ordinary : E → Prop
  edge : E → Sym2 W
  unique : ∀ i j, ordinary i → ordinary j → edge i = edge j → i = j
  exceptional : F → Finset E
  bound : ∀ f, (exceptional f).card ≤ b
  account : ∀ e ∈ G.edgeSet, ¬ ordinary (R.id e) → R.id e ∈ exceptional (B.sign e)
  routes : F → Finset I
  size : ∀ f, (routes f).card ≤ c
  path : I → Sequence H
  cover : ∀ e ∈ G.edgeSet, ordinary (R.id e) → ∃ i ∈ routes (B.sign e),
    (path i).hit (edge (R.id e))
  large : W → Prop
  rule : Continuation W J
  choices : W → J
  tests : ∀ P : Sequence G, P.len = l → P.Eligible R.rule R.choice →
    ∀ j ∈ range (l/h), ∃ (T : SegmentTest W h) (a : Sym2 W → W),
      Oriented large (segmentEdges (fun i => ordinary (R.id (P.edge i)))
        (fun i => edge (R.id (P.edge i))) h j) T a ∧ ¬ T.crowded H rule choices
  passages : ∀ P : Sequence G, P.len = l → P.Eligible R.rule R.choice →
    ∀ f, ∀ i ∈ routes f, ∀ j ∈ range (l/h),
      Passage large (segmentEdges (fun k => ordinary (R.id (P.edge k)))
        (fun k => edge (R.id (P.edge k))) h j) h (path i) rule choices

theorem Fragments.many (M : Fragments R H I J b c h)
    (hg : Girth G (17*l)) (hl : 2 < l) (hh : 0 < h) (hl' : 100*h ≤ l)
    (hb : 100*(3*t*b) ≤ l) (hc : 100*(3*t*c) ≤ h) :
    Many B l t N := by
  apply of_block
  intro P hp x d hx
  let ord := fun i => M.ordinary (R.id (P.edge i))
  let raw := fun i => M.edge (R.id (P.edge i))
  have hi (i) (hi : i < l) (j) (hj : j < l) (he : R.id (P.edge i) = R.id (P.edge j)) :
      i = j := R.injective hg hp.le (by omega) hx (by omega) (by omega) he
  have hadj (i) (hi : i < l) : P.edge i ∈ G.edgeSet := P.adj i (by omega)
  refine many_signs (B.label P) ord raw M.routes M.path hh hl' hb hc ?_ M.size ?_ ?_
    (M.tests P hp (R.eligible hx)) (M.passages P hp (R.eligible hx))
  · intro f
    refine le_trans (card_le_card_of_injOn (fun i => R.id (P.edge i)) ?_ ?_) (M.bound f)
    · intro i he
      obtain ⟨hu,hv,hw⟩ := mem_filter.mp he
      rw [← hw]
      exact M.account _ (hadj _ (mem_range.mp hu)) hv
    · intro i hu j hv he
      exact hi i (mem_range.mp (mem_filter.mp hu).1) j (mem_range.mp (mem_filter.mp hv).1) he
  · intro i hu j hv ha ha' he
    exact hi i hu j hv (M.unique _ _ ha ha' he)
  · intro i hu hv
    exact M.cover _ (hadj _ hu) hv

end LinearArboricity.Terminal.Trace
