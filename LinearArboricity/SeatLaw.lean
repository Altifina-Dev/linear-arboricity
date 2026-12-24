import LinearArboricity.TerminalTags
import LinearArboricity.WaitingSeatBounds

/-! The terminal fragment bounds imply the same law, now with two
different bounds according to the order of the expander. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free.Slots
open Scale Transfer Sequence Directions Trace Signs LocalLemma Sampling Links Fragments

universe u

variable {V A H : Type u} {J I : Type*} [Fintype V] [Fintype A] [Fintype H]
    [Fintype I] {G : SimpleGraph V} {s : Sym2 V → Bool}
    {d K k : ℕ} {S : Slots G s} {y : V → Bool} {pos : I → Position V A}
    {node : I → Option H} {coeff : I → Bool} {P : H → J} {w : J → ℝ}
    {label : Piece V A → Label (Piece V A)} {sign : Piece V A → Bool}

theorem Ready.law {U B L : Type*} [Fintype U] [Fintype B] [Fintype L]
    (h : Ready S y pos node coeff P w k d label sign)
    (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (T : L → B → U → Finset I) (large : L → Prop)
    (hu : Distinct T) (hc : Fintype.card B * (2:ℝ) = k) (hp : 0 < (k : ℝ))
    (hr : ∀ i v, ∑ j, ((T j i v).card : ℝ) ≤ 2*2)
    (hl : ∀ j, large j → ∀ i v a, a ∈ T j i v → node a = none)
    (hs : ∀ j, ¬ large j → ∃ R : Finset H,
      (∀ i v a, a ∈ T j i v → node a = none ∨ ∃ u ∈ R, node a = some u) ∧
      Links.SeparatedBy node (S.targetKey y pos) R) :
    Law T (fun i => S.tag y label (pos i)) 2 k (lastCap d large) ((d : ℝ)^K) := by
  refine hu.terminal large hc hp hr (h.all hd hk) ?_ ?_
  · intro j hj f
    apply h.large (Fragments.tagsAt T j) _ f
    intro a ha
    obtain ⟨i,v,hv⟩ := Fragments.mem_tagsAt.mp ha
    exact hl j hj i v a hv
  · intro j hj f
    obtain ⟨R,hR,he⟩ := hs j hj
    apply h.across (Fragments.tagsAt T j) R _ he f
    intro a ha
    obtain ⟨i,v,hv⟩ := Fragments.mem_tagsAt.mp ha
    exact hR i v a hv

end LinearArboricity.Terminal.Free.Slots
