import LinearArboricity.WaitingTrialCharge
import LinearArboricity.WaitingSheetIndex
import LinearArboricity.LastChoice

/-! Apply the common testing law to an injectively indexed subset of
the positions. Only the original tags enter the physical tests. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free.Slots
open Scale Transfer Sequence Directions Trace Signs LocalLemma Sampling Links Fragments

universe u

variable {V A H : Type u} {J I E : Type*} [Fintype V] [Fintype A] [Fintype H]
    [Fintype I] [Fintype E] {G : SimpleGraph V} {s : Sym2 V → Bool}
    {d K k : ℕ} {S : Slots G s} {y : V → Bool} {pos : I → Position V A}
    {node : I → Option H} {coeff : I → Bool} {P : H → J} {w : J → ℝ}
    {label : Piece V A → Label (Piece V A)} {sign : Piece V A → Bool}

theorem Ready.on_tags {U B L : Type*} [Fintype U] [Fintype B] [Fintype L]
    (h : Ready S y pos node coeff P w k d label sign)
    (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (T : L → B → U → Finset E) (large : L → Prop)
    (f : E → I) (hf : Function.Injective f)
    (hu : Distinct T) (hc : Fintype.card B * (2:ℝ) = k) (hp : 0 < (k : ℝ))
    (hr : ∀ i v, ∑ j, ((T j i v).card : ℝ) ≤ 2*2)
    (hl : ∀ j, large j → ∀ i v a, a ∈ T j i v → node (f a) = none)
    (hs : ∀ j, ¬ large j → ∃ R : Finset H,
      (∀ i v a, a ∈ T j i v → node (f a) = none ∨ ∃ u ∈ R, node (f a) = some u) ∧
      Links.SeparatedBy node (S.targetKey y pos) R) :
    Law T (fun i => S.tag y label (pos (f i))) 2 k (lastCap d large) ((d : ℝ)^K) := by
  refine hu.terminal large hc hp hr ?_ ?_ ?_
  · intro l
    refine le_trans (card_le_card_of_injOn f ?_ hf.injOn) (h.all hd hk l)
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  · intro j hj l
    refine le_trans (card_le_card_of_injOn f ?_ hf.injOn)
      (h.large ((Fragments.tagsAt T j).image f) ?_ l)
    · intro e he
      obtain ⟨he,hh⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_image_of_mem f he,hh⟩
    · intro a ha
      obtain ⟨e,he,rfl⟩ := mem_image.mp ha
      obtain ⟨i,v,hv⟩ := Fragments.mem_tagsAt.mp he
      exact hl j hj i v e hv
  · intro j hj l
    obtain ⟨R,hR,he⟩ := hs j hj
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn f ?_ hf.injOn))
      (h.across ((Fragments.tagsAt T j).image f) R ?_ he l)
    · intro e he
      obtain ⟨he,hh⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_image_of_mem f he,hh⟩
    · intro a ha
      obtain ⟨e,he,rfl⟩ := mem_image.mp ha
      obtain ⟨i,v,hv⟩ := Fragments.mem_tagsAt.mp he
      exact hR i v e hv

omit [Fintype E] in
theorem Ready.choose {U B L : Type u} [Fintype U] [Fintype B] [Fintype L]
    {T : L → B → U → Finset E} {large : L → Prop} {D : L → Payment.Task U k}
    {q t : ℝ} (h : Ready S y pos node coeff P w k d label sign)
    (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K) (hm : (K:ℝ) ≤ L2 d ^ 2000)
    (hlog : 1000 ≤ Real.log d) (hz : Subjects D d q t)
    (X : Finset U) (f : E → I)
    (ht : ∀ j i v, v ∉ Body.verts (D j).J → T j i v = ∅)
    (hl : Law T (fun i => S.tag y label (pos (f i))) 2 k (lastCap d large) ((d : ℝ)^K)) :
    ∃ x, LevelTests D d q t 2 X T (fun i => S.tag y label (pos (f i)))
        (fun i => S.bit y sign (pos (f i))) x ∧
      Children G (target d) ((S.fragmentBoard y label sign).graph x) := by
  obtain ⟨x,hx,hg⟩ := hl.last hz ht hm X (fun i => S.bit y sign (pos (f i))) h.tests
    ((traceCost_le hd hk).trans (trace_bound hlog))
  exact ⟨x,hx,make hd hk x hg⟩

end LinearArboricity.Terminal.Free.Slots
