import LinearArboricity.WaitingTrialSide

/-! Hubs of one expander lie on different sheets. Free tags at
large expanders have no hub. This gives both influence budgets. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Trace Links Signs Free.Slots Fragments

universe u

variable {V U A J W : Type u} {I : Type*} [Fintype V] [Fintype I] [Fintype U]
    [Fintype W] [Fintype J] {L : W → SimpleGraph V} {T Z : Finset (W × V)}
    {p : W × V → W × V → Bool} {Q : Finset (Option U)} {D : Input (W × V) I U}
    {s : Sym2 (W × V) → Bool} {S : Free.Slots (sheets L) s} {y : W × V → Bool}
    {pos : D.Choice (sheets L) T p Q → Position (W × V) (Extra Q)}
    {d K k : ℕ} {P : U → J} {w : J → ℝ} {M : Finset (Sym2 V)} {B : Finset ↥M}
    {label : Piece (W × V) (Extra Q) → Label (Piece (W × V) (Extra Q))}
    {sign : Piece (W × V) (Extra Q) → Bool} {group : U → W}
    {tags : J → W → V → Finset I} {large : J → Prop}

structure Groups (D : Input (W × V) I U) (tags : J → W → V → Finset I)
    (P : U → J) (group : U → W) (large : J → Prop) : Prop where
  assigned : ∀ i u, D.node i = some u → group u = (D.place i).1.1
  injective : ∀ j, Set.InjOn group ↑(univ.filter fun u => P u = j)
  free : ∀ j, large j → ∀ i v a, a ∈ tags j i v → D.node a = none
  hits : ∀ j i v a, a ∈ tags j i v → ∀ u, D.node a = some u → P u = j
  atVertex : ∀ j i v a, a ∈ tags j i v → (D.place a).1 = (i,v)
  distinct : Distinct tags
  fits : ∀ i v, ∑ j, ((tags j i v).card : ℝ) ≤ 2*2

omit [Fintype J] in
lemma aligned (h : (D.pad (sheets L) T p).Placement Z p Q S pos)
    (hg : ∀ i u, D.node i = some u → group u = (D.place i).1.1)
    (a : D.Choice (sheets L) T p Q) (u : U)
    (hu : (D.pad (sheets L) T p).outlet Q a = some u) :
    group u = index (fun b : Extra Q => group b.1.val) (pos a).1 := by
  rcases a with (i|b)|a
  · obtain ⟨b,hb,_⟩ := h.mark (.inl i)
    rw [hb]
    exact hg i u hu
  · exact Option.noConfusion hu
  · have hh : a.1.val = u := Option.some.inj hu
    rw [h.extra,← hh]
    rfl

theorem Groups.law (g : Groups D tags P group large)
    (h : (D.pad (sheets L) T p).Placement Z p Q S pos)
    (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hc : Fintype.card W * (2:ℝ) = k) (hp : 0 < (k : ℝ))
    (hr : Ready (S.restrict (after_le (sheets L) (Sym2.map Prod.snd) B)) y
      (shuffle y ∘ pos) ((D.pad (sheets L) T p).outlet Q)
      ((D.pad (sheets L) T p).coeff Q) P w k d label sign) :
    Law tags (fun i => (S.restrict (after_le (sheets L) (Sym2.map Prod.snd) B)).tag y label
      (shuffle y (pos (D.original (sheets L) T p Q i)))) 2 k (lastCap d large) ((d:ℝ)^K) := by
  refine hr.on_tags hd hk tags large (D.original (sheets L) T p Q) Input.original_injective
    g.distinct hc hp g.fits g.free ?_
  intro j _
  refine ⟨univ.filter fun u => P u = j,?_,
    after_separated _ _ (aligned h g.assigned) (g.injective j) S y⟩
  intro i v a ha
  cases hu : D.node a with
  | none => exact Or.inl hu
  | some u => exact Or.inr ⟨u,mem_filter.mpr ⟨mem_univ _,g.hits j i v a ha u hu⟩,hu⟩

end LinearArboricity.Terminal.Project
