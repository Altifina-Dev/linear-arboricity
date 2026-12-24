import LinearArboricity.GrowEar

/-! Witnesses for a vertex with many incident short-cycle edges. The
radius bound is measured in the ambient graph. This weaker property
suffices to enumerate witnesses from any one of their vertices. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {v z : V}
    {U A : Finset V} {F : Finset (Sym2 V)} {s g : ℕ}

structure Witness (G : SimpleGraph V) (v : V) (s g : ℕ)
    (U : Finset V) (F : Finset (Sym2 V)) : Prop where
  center : v ∈ U
  contained : Internal U F
  robust : Robust U F
  sub : ∀ e ∈ F, e ∈ G.edgeSet
  excess : F.card + 1 = U.card + s
  small : F.card ≤ s * g
  radius : U ⊆ Body.ball G v g

def Returns (G : SimpleGraph V) (v : V) (g : ℕ) (A : Finset V) : Prop :=
  ∀ y ∈ A, ∃ (e : G.Adj v y) (q : G.Walk y v), (q.cons e).IsCycle ∧ (q.cons e).length ≤ g

theorem single (G : SimpleGraph V) (v : V) (g : ℕ) : Witness G v 0 g {v} ∅ := by
  refine ⟨by simp, by simp [Internal], ?_, by simp, by simp, by simp, ?_⟩
  · intro e P h x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
  · intro x hx
    rw [mem_singleton.mp hx]
    exact mem_filter.mpr ⟨mem_univ _, .nil, by simp⟩

theorem Witness.add (h : Witness G v s g U F) {p : G.Walk v z} (hp : Ear U F p)
    (hl : p.length ≤ g) :
    Witness G v (s + 1) g (U ∪ p.support.toFinset) (F ∪ p.edges.toFinset) := by
  have he : (F ∪ p.edges.toFinset).card = F.card + p.length := by
    rw [card_union_of_disjoint hp.fresh,List.toFinset_card_of_nodup hp.trail,Walk.length_edges]
  refine ⟨mem_union_left _ h.center, h.contained.add p, h.robust.add hp.start hp.stop hp.trail,
    ?_, ?_, ?_, ?_⟩
  · intro e he
    exact (mem_union.mp he).elim (h.sub e)
      (fun hh => p.edges_subset_edgeSet (List.mem_toFinset.mp hh))
  · have hs : (U ∪ p.support.toFinset).card =
        U.card + (p.support.toFinset \ U).card := by
      conv_lhs => rw [← union_sdiff_self_eq_union]
      exact card_union_of_disjoint disjoint_sdiff_self_right
    have := h.excess
    have := hp.count
    omega
  · rw [he,Nat.succ_mul]
    exact Nat.add_le_add h.small hl
  · apply union_subset h.radius
    intro x hx
    have hh := List.mem_toFinset.mp hx
    exact mem_filter.mpr ⟨mem_univ _,p.takeUntil x hh,(p.length_takeUntil_le hh).trans hl⟩

theorem extract (r : Returns G v g A) (ha : 2 * s ≤ A.card) :
    ∃ U F, Witness G v s g U F ∧ (A.filter fun y => s(v,y) ∈ F).card ≤ 2 * s := by
  induction s with
  | zero => exact ⟨_,_,single G v g,by simp⟩
  | succ s ih =>
    obtain ⟨U,F,h,hh⟩ := ih (by omega)
    have hm : ∃ y ∈ A, s(v,y) ∉ F := by
      by_contra! hno
      rw [filter_true_of_mem hno] at hh
      omega
    obtain ⟨y,hy,he⟩ := hm
    obtain ⟨e,q,hc,hl⟩ := r y hy
    obtain ⟨hq,hne⟩ := (Walk.cons_isCycle_iff q e).mp hc
    obtain ⟨z,p,hp,_,hlt⟩ := grow h.contained h.center e he q hq hne
    refine ⟨_,_,h.add hp (hlt.trans hl),?_⟩
    have hu : (A.filter fun y => s(v,y) ∈ F ∪ p.edges.toFinset) =
        (A.filter fun y => s(v,y) ∈ F) ∪ (A.filter fun y => s(v,y) ∈ p.edges) := by
      ext
      simp only [mem_filter,mem_union,List.mem_toFinset]
      tauto
    rw [hu,Nat.mul_succ]
    exact (card_union_le _ _).trans (Nat.add_le_add hh (hp.ends A))

end LinearArboricity.Potential
