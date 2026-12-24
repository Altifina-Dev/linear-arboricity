import LinearArboricity.KernelCycles

/-! Ears in the short-cycle argument of §9.2.1. Stop at the first return
to the vertices already reached. Keeping this prefix, rather than the
entire cycle, increases the excess by exactly one. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} {G : SimpleGraph V} {x y z : V}
    {U : Finset V} {F : Finset (Sym2 V)}

def Internal (U : Finset V) (F : Finset (Sym2 V)) : Prop :=
  ∀ x y, s(x,y) ∈ F → x ∈ U ∧ y ∈ U

/-- All vertices of the prefix before its last vertex are new.
Every traversed edge starts at a new vertex. -/
structure Prefix (U : Finset V) {x z : V} (q : G.Walk x z) : Prop where
  stop : z ∈ U
  count : (q.support.toFinset \ U).card = q.length
  fresh : ∀ F, Internal U F → ∀ e ∈ q.edges, e ∉ F
  old : x ∈ U → q.edges = []
  once : ∀ a ∈ U, ∀ b c, s(a,b) ∈ q.edges → s(a,c) ∈ q.edges → b = c

theorem first_return {p : G.Walk x y} (hp : p.IsPath) (hy : y ∈ U) :
    ∃ (z : V) (q : G.Walk x z), Prefix U q ∧ q.edges ⊆ p.edges ∧
      q.edges.Nodup ∧ q.length ≤ p.length ∧ q.support ⊆ p.support := by
  induction p with
  | nil => exact ⟨_, .nil, ⟨hy,by simp [hy],by simp,by simp,by simp⟩,
      by simp,by simp,by simp,by simp⟩
  | @cons x w y e p ih =>
    by_cases hx : x ∈ U
    · exact ⟨x, .nil, ⟨hx,by simp [hx],by simp,by simp,by simp⟩,
        by simp,by simp,by simp,by simp⟩
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨z,q,hq,hs,hn,hl,hu⟩ := ih hp.1 hy
    have hnx : x ∉ q.support := fun h => hp.2 (hu h)
    have hne : s(x,w) ∉ q.edges := fun h => hnx (q.fst_mem_support_of_mem_edges h)
    refine ⟨z, .cons e q, ⟨hq.stop,?_,?_,fun h => (hx h).elim,?_⟩, ?_, ?_, ?_, ?_⟩
    · have he : (insert x q.support.toFinset) \ U =
          insert x (q.support.toFinset \ U) := by
        ext t
        by_cases ht : t = x
        · simp [ht,hx]
        · simp [ht]
      rw [Walk.support_cons,List.toFinset_cons,he,card_insert_of_notMem
        (fun h => hnx (List.mem_toFinset.mp (mem_sdiff.mp h).1)),hq.count,Walk.length_cons]
    · intro F hF a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact fun h => hx (hF x w h).1
      · exact hq.fresh F hF a ha
    · intro a ha b c hb hc
      have hh (t) (ht : s(a,t) = s(x,w)) : a = w ∧ t = x := by
        rcases Sym2.eq_iff.mp ht with ⟨eq,_⟩ | he
        · exact (hx (eq ▸ ha)).elim
        · exact he
      rw [Walk.edges_cons] at hb hc
      rcases List.mem_cons.mp hb with eb | eb <;> rcases List.mem_cons.mp hc with ec | ec
      · exact (hh _ eb).2.trans (hh _ ec).2.symm
      · rw [hq.old ((hh _ eb).1 ▸ ha)] at ec
        contradiction
      · rw [hq.old ((hh _ ec).1 ▸ ha)] at eb
        contradiction
      · exact hq.once a ha b c eb ec
    · rw [Walk.edges_cons,Walk.edges_cons]
      exact List.cons_subset_cons _ hs
    · exact List.nodup_cons.mpr ⟨hne,hn⟩
    · rw [Walk.length_cons,Walk.length_cons]
      exact Nat.succ_le_succ hl
    · rw [Walk.support_cons,Walk.support_cons]
      exact List.cons_subset_cons _ hu

end LinearArboricity.Potential
