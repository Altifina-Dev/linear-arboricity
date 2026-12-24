import LinearArboricity.WaitingFragmentTrace

/-! A simple passage can meet a hub at most twice in its endpoint
positions. This gives the per-hub influence bound of a reversal. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions Sequence Trace

universe u

variable {V D : Type u} {W E J A U : Type*} [Fintype V] {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r b m n k N l M t : ℕ} {u v : V} {e f : E}
    {hub large : V → Prop} {P : V → J} {w : J → ℝ} {L : ℝ} {π : Continuation V A}
    {x : V → A} {G : SimpleGraph V} {Z : D → Finset (Sym2 V)}

omit [Fintype V] in
lemma at_vertex (Q : Sequence G) (v : V) :
    ∃ B : Finset (Sym2 V), B.card ≤ 2 ∧ ∀ e, Q.hit e → v ∈ e → e ∈ B := by
  let left := (range Q.len).filter fun i => Q.atV i = v
  let right := (range Q.len).filter fun i => Q.atV (i+1) = v
  have hl : left.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    by_cases h : 0 < i
    · exact Q.simple _ _ h hi hj.le (hi'.trans hj'.symm)
    by_cases h' : 0 < j
    · exact (Q.simple _ _ h' hj hi.le (hj'.trans hi'.symm)).symm
    omega
  have hr : right.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    by_cases h : i+1 < Q.len
    · exact Nat.succ.inj (Q.simple _ _ (by omega) h hj (hi'.trans hj'.symm))
    by_cases h' : j+1 < Q.len
    · exact Nat.succ.inj (Q.simple _ _ (by omega) h' hi (hj'.trans hi'.symm)).symm
    omega
  refine ⟨(left ∪ right).image Q.edge,
    card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add hl hr)),?_⟩
  rintro _ ⟨i,hi,rfl⟩ hv
  refine mem_image_of_mem _ ?_
  rcases Sym2.mem_iff.mp hv with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hi,h.symm⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hi,h.symm⟩)

namespace FragmentPlan

variable (p : FragmentPlan g c S R r hub P w k m n L A π x large N)

lemma hub_size (hr : 2 ≤ r) (i : Label E) (v : V) :
    Signs.degree g (p.occupied i) v ≤ 2*(2*r+2+12*n + (2*(4+30*n)+1)*2) := by
  let T := (p.occupied i).filter fun e => v ∈ endpoints g e
  have hd : Signs.degree g (p.occupied i) v ≤ 2*T.card := by
    have he : Signs.degree g (p.occupied i) v = ∑ e ∈ T, inc g e v := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro e he hn
      have hh : v ∉ endpoints g e := fun h => hn (mem_filter.mpr ⟨he,h⟩)
      simp only [endpoints,Sym2.mem_iff,not_or] at hh
      simp [inc,Ne.symm hh.1,Ne.symm hh.2]
    rw [he]
    have hu (e) (_ : e ∈ T) : inc g e v ≤ 2 := by unfold inc; split_ifs <;> decide
    simpa [mul_comm] using sum_le_sum hu
  choose D hD hf using fun q : Sequence (graph g (ordinary g R r)) => at_vertex q v
  let U := T ∩ ordinary g R r
  have hc : U.card ≤ (2*(4+30*n)+1)*2 := by
    refine le_trans (card_le_card_of_injOn (endpoints g) (t := (p.routed i).biUnion D)
      ?_ ((simple hr).mono (show (↑U : Set E) ⊆ ↑(ordinary g R r) from
        fun _ h => (mem_inter.mp h).2))) (card_biUnion_le.trans ?_)
    · intro e he
      obtain ⟨he,ho⟩ := mem_inter.mp he
      obtain ⟨he,hh⟩ := mem_filter.mp he
      obtain ⟨q,hq,ht⟩ := p.cover e ho
      rw [(mem_filter.mp he).2] at hq
      exact mem_biUnion.mpr ⟨q,hq,hf q _ ht hh⟩
    · have hh := sum_le_sum (s := p.routed i) fun q _ => hD q
      rw [sum_const,smul_eq_mul] at hh
      exact hh.trans (Nat.mul_le_mul_right _ (p.count i))
  have hs : T ⊆ (p.occupied i \ ordinary g R r) ∪ U := by
    intro e he
    by_cases ho : e ∈ ordinary g R r
    · exact mem_union_right _ (mem_inter.mpr ⟨he,ho⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp he).1,ho⟩)
  exact hd.trans (Nat.mul_le_mul_left _
    ((card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add (p.exceptional_bound i) hc))))

end FragmentPlan
end LinearArboricity.Terminal.Links
