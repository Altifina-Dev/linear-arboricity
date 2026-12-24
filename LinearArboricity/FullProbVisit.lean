import LinearArboricity.Basic

/-! A connected vertex set admits a closed tour starting at any of its
vertices. Insert one out-and-back step each time the visited set grows. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.FullProb

variable {V : Type*} {G : SimpleGraph V} {v x y : V} {U T : Finset V}

lemma detour {w : V} (p : G.Walk v w) (hx : x ∈ p.support) (ha : G.Adj x y) :
    ∃ q : G.Walk v w, q.length = p.length + 2 ∧ q.support.toFinset = insert y p.support.toFinset := by
  induction p with
  | nil =>
    simp at hx
    subst x
    exact ⟨.cons ha (.cons ha.symm .nil),rfl,by simp⟩
  | @cons v u w h p ih =>
    rw [Walk.support_cons,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact ⟨.cons ha (.cons ha.symm (.cons h p)),rfl,by simp [insert_comm]⟩
    obtain ⟨q,hq,hs⟩ := ih hx
    exact ⟨.cons h q,by simp [hq],by simp [hs,insert_comm]⟩

lemma fresh_neighbor (hc : (G.induce (U : Set V)).Connected) (hv : v ∈ T) (ht : T ⊂ U) :
    ∃ x ∈ T, ∃ y ∈ U, y ∉ T ∧ G.Adj x y := by
  by_contra! h
  apply ht.2
  intro y hy
  have hh (z : ↥(U : Set V)) : z.val ∈ T := by
    let a : ↥(U : Set V) := ⟨v,ht.1 hv⟩
    have hr := hc.preconnected a z
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact hv
    | @tail x y _ ha ih => exact by_contra fun hn => h x ih y y.property hn ha
  exact hh ⟨y,hy⟩

theorem tour (hc : (G.induce (U : Set V)).Connected) (hv : v ∈ U) :
    ∃ p : G.Walk v v, p.support.toFinset = U ∧ p.length + 2 = 2*U.card := by
  suffices hh : ∀ n : ℕ, n < U.card → ∃ p : G.Walk v v,
      p.support.toFinset ⊆ U ∧ p.support.toFinset.card = n+1 ∧ p.length = 2*n by
    have hn := card_pos.mpr (show U.Nonempty from ⟨_,hv⟩)
    obtain ⟨p,hp,he,hl⟩ := hh (U.card-1) (by omega)
    exact ⟨p,eq_of_subset_of_card_le hp (by omega),by omega⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨.nil,by simp [hv],by simp,by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨p,hp,he,hl⟩ := ih (by omega)
    obtain ⟨x,hx,y,hy,hy',ha⟩ := fresh_neighbor hc
      (List.mem_toFinset.mpr p.start_mem_support) (show p.support.toFinset ⊂ U from ⟨hp,fun hu => by have := card_le_card hu; omega⟩)
    obtain ⟨q,hq,hs⟩ := detour p (List.mem_toFinset.mp hx) ha
    exact ⟨q,hs.symm ▸ insert_subset hy hp,by rw [hs,card_insert_of_notMem hy',he],by omega⟩

end LinearArboricity.FullProb
