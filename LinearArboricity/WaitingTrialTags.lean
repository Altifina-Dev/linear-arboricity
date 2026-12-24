import LinearArboricity.WaitingTrialBoth

/-! The colouring respects each retained tag pair. Every vertex
has space in the two children for the tags sent to that child. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project.Input
open Transfer Sequence Directions Trace Signs Free.Slots

universe u

variable {V U : Type u} {I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G F : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {D : Input V I U} {s : Sym2 V → Bool}
    {S : Free.Slots G s} {y : V → Bool}
    {pos : D.Choice G T p Q → Position V (Extra Q)}

namespace Placement

variable (h : (D.pad G T p).Placement K p Q S pos)

include h

lemma at_vertex (i : I) (y : V → Bool) :
    ∃ b, (shuffle y (pos (D.original G T p Q i))).1 = .inl ((D.place i).1,b) := by
  obtain ⟨b,hb,_⟩ := h.mark (.inl i)
  change (pos (D.original G T p Q i)).1 = .inl ((D.place i).1,b) at hb
  generalize pos (D.original G T p Q i) = a at hb ⊢
  obtain ⟨a,z⟩ := a
  change a = _ at hb
  subst a
  exact ⟨_,rfl⟩

lemma at_kept (i : I) (hy : ∀ v ∈ K, y v = false) (hi : (D.place i).1 ∈ K) :
    (shuffle y (pos (D.original G T p Q i))).1 = .inl (D.place i) := by
  obtain ⟨b,hb,he⟩ := h.mark (.inl i)
  change (pos (D.original G T p Q i)).1 = .inl ((D.place i).1,b) at hb
  rw [shuffle_kept hy hi ⟨_,hb⟩,hb,he hi]
  rfl

variable (hs : F ≤ G) (label : Piece V (Extra Q) → Links.Label (Piece V (Extra Q)))
    (sign : Piece V (Extra Q) → Bool) (x : Links.Label (Piece V (Extra Q)) → Bool)

lemma fits (y : V → Bool) (v : V) (c : Bool) :
    (((S.restrict hs).fragmentBoard y label sign).graph x c).degree v +
      (univ.filter fun i => (D.place i).1 = v ∧
        (S.restrict hs).colour y label sign x (shuffle y (pos (D.original G T p Q i))) = c).card ≤ 2 := by
  let f := shuffle y ∘ pos ∘ D.original G T p Q
  have hf : Function.Injective f :=
    (shuffle_twice y).injective.comp (h.distinct.comp original_injective)
  rw [← filter_filter]
  exact capacity _ _ hf (fun i => (h.free _).shuffle hs y)
    (fun i hi => (mem_filter.mp hi).2 ▸ h.at_vertex i y) x c

lemma paired (hy : ∀ v ∈ K, y v = false) {i j : I} (hi : (D.place i).1 ∈ K)
    (he : D.place i = D.place j)
    (hc : (S.restrict hs).colour y label sign x (shuffle y (pos (D.original G T p Q i))) =
      (S.restrict hs).colour y label sign x (shuffle y (pos (D.original G T p Q j)))) : i = j := by
  have ha := h.at_kept i hy hi
  have hb := h.at_kept j hy (he ▸ hi)
  rw [he] at ha
  apply original_injective (D := D) (G := G) (T := T) (p := p) (Q := Q)
  apply h.distinct
  apply (shuffle_twice y).injective
  generalize shuffle y (pos (D.original G T p Q i)) = a at hc ha ⊢
  generalize shuffle y (pos (D.original G T p Q j)) = b at hc hb ⊢
  rcases a with ⟨a,l⟩
  rcases b with ⟨b,m⟩
  change a = _ at ha
  change b = _ at hb
  subst a b
  exact Prod.ext rfl (opposite_colour _ _ _ _ _ _ _ _ hc)

end Placement

end LinearArboricity.Terminal.Project.Input
