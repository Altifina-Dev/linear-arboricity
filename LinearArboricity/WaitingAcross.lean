import LinearArboricity.WaitingSelectLinks

/-! A single expander may have hubs in several groups. A passage
meets at most one of them when no raw edges link distinct groups. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions Sequence Trace

universe u

variable {V D : Type u} {W E J A U : Type*} [Fintype V] {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r b m n k N l M t : ℕ} {u v : V} {e f : E}
    {hub large : V → Prop} {P : V → J} {w : J → ℝ} {L : ℝ} {π : Continuation V A}
    {x : V → A} {G : SimpleGraph V} {Z : D → Finset (Sym2 V)}

def Separated (g : Ends E V) (S : Finset E) (Y : Finset V) :=
  ∀ v ∈ Y, ∀ w ∈ Y, (∀ Z : V → Prop,
    (∀ e ∈ S, Z (g e false) ↔ Z (g e true)) → (Z v ↔ Z w)) → v = w

omit [Fintype V] in
lemma stable_path (Q : Sequence (graph g R)) {Z : V → Prop} (hs : R ⊆ S)
    (hz : ∀ e ∈ S, Z (g e false) ↔ Z (g e true))
    (i) (hi : i ≤ Q.len) : Z (Q.atV i) ↔ Z (Q.atV 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨⟨e,b⟩,he,hv,hw,_⟩ := dart (Q.adj i hi)
    refine Iff.trans ?_ (ih (by omega))
    rw [← hw,← hv]
    cases b
    · exact (hz _ (hs he)).symm
    · exact hz _ (hs he)

omit [Fintype V] in
lemma at_family (Q : Sequence (graph g R)) (Y : Finset V) (hs : R ⊆ S) (h : Separated g S Y) :
    ∃ B : Finset (Sym2 V), B.card ≤ 2 ∧ ∀ e, Q.hit e → (∃ v ∈ Y, v ∈ e) → e ∈ B := by
  by_cases hh : ∃ i ≤ Q.len, Q.atV i ∈ Y
  · obtain ⟨i,hi,hu⟩ := hh
    obtain ⟨B,hB,hb⟩ := at_vertex Q (Q.atV i)
    refine ⟨B,hB,?_⟩
    rintro e he ⟨v,hv,he'⟩
    refine hb _ he ?_
    have ht : ∃ j ≤ Q.len, Q.atV j = v := by
      obtain ⟨j,hj,rfl⟩ := he
      rcases Sym2.mem_iff.mp he' with h|h
      · exact ⟨j,hj.le,h.symm⟩
      · exact ⟨j+1,hj,h.symm⟩
    obtain ⟨j,hj,rfl⟩ := ht
    rwa [h _ hu _ hv (fun Z hz => (stable_path Q hs hz _ hi).trans (stable_path Q hs hz _ hj).symm)]
  · refine ⟨∅,by simp,?_⟩
    rintro _ ⟨j,hj,rfl⟩ ⟨v,hv,he⟩
    exfalso
    rcases Sym2.mem_iff.mp he with h|h
    · exact hh ⟨j,hj.le,h ▸ hv⟩
    · exact hh ⟨j+1,hj,h ▸ hv⟩

namespace FragmentPlan

variable (p : FragmentPlan g c S R r hub P w k m n L A π x large N)

lemma across (hr : 2 ≤ r) (hs : R ⊆ S) (i : Label E) (Y : Finset V)
    (hy : Separated g S Y) :
    ∑ v ∈ Y, Signs.degree g (p.occupied i) v ≤ 2*(2*r+2+12*n + (2*(4+30*n)+1)*2) := by
  let T := (p.occupied i).filter fun e => ∃ v ∈ Y, v ∈ endpoints g e
  have hd : ∑ v ∈ Y, Signs.degree g (p.occupied i) v ≤ 2*T.card := by
    unfold Signs.degree
    rw [sum_comm]
    have he : ∑ e ∈ p.occupied i, ∑ v ∈ Y, inc g e v = ∑ e ∈ T, ∑ v ∈ Y, inc g e v := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro e he hn
      refine sum_eq_zero fun v hv => ?_
      have hh : v ∉ endpoints g e := fun h => hn (mem_filter.mpr ⟨he,v,hv,h⟩)
      simp only [endpoints,Sym2.mem_iff,not_or] at hh
      simp [inc,Ne.symm hh.1,Ne.symm hh.2]
    rw [he]
    have hu (e) (_ : e ∈ T) : ∑ v ∈ Y, inc g e v ≤ 2 := by
      simp only [inc,sum_add_distrib,sum_ite_eq]
      split_ifs <;> decide
    simpa [mul_comm] using sum_le_sum hu
  choose D hD hf using fun q : Sequence (graph g (ordinary g R r)) =>
    at_family q Y (sdiff_subset.trans hs) hy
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
