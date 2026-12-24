import LinearArboricity.WaitingTrialGroups

/-! Pairing a tag with an adjacent real edge of the same colour
forces opposite parts. This excludes every returning edge reserved
in the part of a positive tag. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project.Input.Placement
open Transfer Sequence Directions Trace Signs Free.Slots

universe u

variable {V U : Type u} {I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G F : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {D : Input V I U} {s : Sym2 V → Bool}
    {S : Free.Slots G s} {y : V → Bool}
    {pos : D.Choice G T p Q → Position V (Extra Q)}

lemma real_other (h : (D.pad G T p).Placement K p Q S pos)
    (hs : F ≤ G) (label : Piece V (Extra Q) → Links.Label (Piece V (Extra Q)))
    (sign : Piece V (Extra Q) → Bool) (x : Links.Label (Piece V (Extra Q)) → Bool)
    (hy : ∀ v ∈ K, y v = false) {i : I} (hi : (D.place i).1 ∈ K)
    {u : V} {c : Bool}
    (hc : (S.restrict hs).colour y label sign x (shuffle y (pos (D.original G T p Q i))) = c)
    (hu : (((S.restrict hs).fragmentBoard y label sign).graph x c).Adj (D.place i).1 u) :
    p (D.place i).1 u ≠ (D.place i).2 := by
  intro he
  let a := (S.restrict hs).realPos y (Extra Q) (D.place i).1 u
  have hh : a.1 = .inl (D.place i) := by
    simp [a,realPos,seat,part,Free.Slots.restrict,hy _ hi,h.real _ hi _ (hs hu.1),he]
  have hb := h.at_kept i hy hi
  have ha := (real_iff _ _ _ _ _ _ hu.1).mp hu
  have hn := (h.free (D.original G T p Q i)).shuffle hs y _ _ hu.1
  change (S.restrict hs).colour y label sign x a = c at ha
  change a ≠ _ at hn
  apply hn
  generalize shuffle y (pos (D.original G T p Q i)) = b at hc hb ⊢
  revert hh ha
  generalize a = a'
  rcases a' with ⟨a',l⟩
  rcases b with ⟨b,m⟩
  intro ha' ha
  change a' = _ at ha'
  change b = _ at hb
  subst a' b
  exact Prod.ext rfl (opposite_colour _ _ _ _ _ _ _ _ (ha.trans hc.symm))

end LinearArboricity.Terminal.Project.Input.Placement
