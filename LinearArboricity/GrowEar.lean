import LinearArboricity.Robust

/-! A single ear uses one more edge than the number of new vertices.
At the original endpoint it uses at most two incident edges. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} {G : SimpleGraph V} {x y z : V}
    {U : Finset V} {F : Finset (Sym2 V)}

structure Ear (U : Finset V) (F : Finset (Sym2 V)) {x z : V}
    (p : G.Walk x z) : Prop where
  start : x ∈ U
  stop : z ∈ U
  positive : 0 < p.length
  trail : p.edges.Nodup
  fresh : Disjoint F p.edges.toFinset
  count : (p.support.toFinset \ U).card + 1 = p.length
  ends : ∀ A : Finset V, (A.filter fun y => s(x,y) ∈ p.edges).card ≤ 2

theorem grow (h : Internal U F) (hx : x ∈ U) (e : G.Adj x y)
    (he : s(x,y) ∉ F) (q : G.Walk y x) (hq : q.IsPath) (hne : s(x,y) ∉ q.edges) :
    ∃ (z : V) (p : G.Walk x z), Ear U F p ∧ p.edges ⊆ (q.cons e).edges ∧
      p.length ≤ (q.cons e).length := by
  obtain ⟨z,r,hr,hs,hn,hl,_⟩ := first_return hq hx
  refine ⟨z,r.cons e,⟨hx,hr.stop,by simp,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [Walk.edges_cons]
    exact List.nodup_cons.mpr ⟨fun h => hne (hs h), hn⟩
  · refine disjoint_left.mpr fun a ha hb => ?_
    rw [List.mem_toFinset, Walk.edges_cons,List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact he ha
    · exact hr.fresh F h a hb ha
  · have eq : insert x r.support.toFinset \ U = r.support.toFinset \ U := by
      ext t
      by_cases ht : t = x
      · simp [ht,hx]
      · simp [ht]
    rw [Walk.support_cons,List.toFinset_cons,eq,hr.count,Walk.length_cons]
  · intro A
    let B := A.filter fun w => s(x,w) ∈ r.edges
    have hh : B.card ≤ 1 := card_le_one.mpr fun b hb c hc =>
      hr.once x hx b c (mem_filter.mp hb).2 (mem_filter.mp hc).2
    refine le_trans (card_le_card (t := insert y B) ?_) ((card_insert_le _ _).trans (by omega))
    intro w hw
    obtain ⟨hw,hh⟩ := mem_filter.mp hw
    rw [Walk.edges_cons,List.mem_cons] at hh
    rcases hh with hh | hh
    · exact mem_insert.mpr (.inl (by simpa [e.ne] using hh))
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hw,hh⟩)
  · rw [Walk.edges_cons, Walk.edges_cons]
    exact List.cons_subset_cons _ hs
  · rw [Walk.length_cons, Walk.length_cons]
    exact Nat.succ_le_succ hl

end LinearArboricity.Potential
