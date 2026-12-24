import LinearArboricity.CountWitness

/-! Claim on a witness through a specified vertex in §9.2.1.
Here the radius is in the witness itself. The larger family counted
by the potential only imposes the ambient radius bound. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {v x : V}
    {U A : Finset V} {F : Finset (Sym2 V)} {s g : ℕ}

def graphOf (F : Finset (Sym2 V)) : SimpleGraph V := fromEdgeSet (F : Set (Sym2 V))

structure FullWitness (G : SimpleGraph V) (v : V) (s g : ℕ)
    (U : Finset V) (F : Finset (Sym2 V)) : Prop where
  center : v ∈ U
  contained : Internal U F
  sub : ∀ e ∈ F, e ∈ G.edgeSet
  excess : F.card + 1 = U.card + s
  small : F.card ≤ s*g
  radius : U ⊆ Body.ball (graphOf F) v g
  noBridge : ∀ e, ¬(graphOf F).IsBridge e

omit [Fintype V] in
private theorem edge_iff (hs : ∀ e ∈ F, e ∈ G.edgeSet) (e : Sym2 V) :
    e ∈ (graphOf F).edgeSet ↔ e ∈ F := by
  induction e using Sym2.inductionOn with
  | _ x y => exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,(show G.Adj x y from hs _ h).ne⟩⟩

theorem FullWitness.relax (h : FullWitness G v s g U F) : Witness G v s g U F := by
  have sub : graphOf F ≤ G := fun _ _ he ↦ h.sub _ he.1
  have reach (x) (hx : x ∈ U) : (graphOf F).Reachable v x := by
    obtain ⟨_,p,_⟩ := mem_filter.mp (h.radius hx)
    exact ⟨p⟩
  refine ⟨h.center,h.contained,?_,h.sub,h.excess,h.small,?_⟩
  · intro e P keep x hx y hy
    obtain ⟨p⟩ := (reach x hx).symm.trans (reach y hy)
    refine along p fun a b he ↦ ?_
    have ha := p.edges_subset_edgeSet he
    by_cases hn : s(a,b) = e
    · have nb := h.noBridge s(a,b)
      rw [isBridge_iff_adj_and_forall_walk_mem_edges] at nb
      obtain ⟨q,hq⟩ := not_forall.mp (fun h ↦ nb ⟨ha,h⟩)
      refine along q fun c d hc ↦ keep c d ((edge_iff h.sub _).mp
        (q.edges_subset_edgeSet hc)) ?_
      exact fun he ↦ hq (he.trans hn.symm ▸ hc)
    · exact keep a b ((edge_iff h.sub _).mp ha) hn
  · intro y hy
    obtain ⟨_,p,hp⟩ := mem_filter.mp (h.radius hy)
    exact mem_filter.mpr ⟨mem_univ _,p.map (.ofLE sub),by rwa [Walk.length_map]⟩

theorem Witness.no_bridge (h : Witness G v s g U F) (e) : ¬(graphOf F).IsBridge e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [isBridge_iff_adj_and_forall_walk_mem_edges]
    rintro ⟨he,hall⟩
    obtain ⟨q,_,hn,hf⟩ := h.robust.return_path h.contained h.sub he.1
    have hh := hall (q.transfer (graphOf F) (fun e he ↦ (edge_iff h.sub _).mpr (hf e he))).reverse
    rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_transfer] at hh
    exact hn hh

private theorem extract_paths (r : Returns G v g A) (ha : 2*s ≤ A.card) :
    ∃ U F, Witness G v s g U F ∧
      (∀ x ∈ U, ∃ p : G.Walk v x, p.length ≤ g ∧ ∀ e ∈ p.edges, e ∈ F) ∧
      (A.filter fun y ↦ s(v,y) ∈ F).card ≤ 2*s := by
  induction s with
  | zero =>
    refine ⟨_,_,single G v g,?_,by simp⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨.nil,by simp⟩
  | succ s ih =>
    obtain ⟨U,F,h,paths,hh⟩ := ih (by omega)
    have hm : ∃ y ∈ A, s(v,y) ∉ F := by
      by_contra! hno
      rw [filter_true_of_mem hno] at hh
      omega
    obtain ⟨y,hy,he⟩ := hm
    obtain ⟨e,q,hc,hl⟩ := r y hy
    obtain ⟨hq,hne⟩ := (Walk.cons_isCycle_iff q e).mp hc
    obtain ⟨z,p,hp,_,hlt⟩ := grow h.contained h.center e he q hq hne
    refine ⟨_,_,h.add hp (hlt.trans hl),?_,?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨w,hw,hs⟩ := paths x hx
        exact ⟨w,hw,fun e he ↦ mem_union_left _ (hs e he)⟩
      · have ht := List.mem_toFinset.mp hx
        refine ⟨p.takeUntil x ht,(p.length_takeUntil_le ht).trans (hlt.trans hl),?_⟩
        exact fun _ he ↦ mem_union_right _ (List.mem_toFinset.mpr (p.edges_takeUntil_subset ht he))
    · have hu : (A.filter fun y ↦ s(v,y) ∈ F ∪ p.edges.toFinset) =
          (A.filter fun y ↦ s(v,y) ∈ F) ∪ (A.filter fun y ↦ s(v,y) ∈ p.edges) := by
        ext
        simp only [mem_filter,mem_union,List.mem_toFinset]
        tauto
      rw [hu,Nat.mul_succ]
      exact (card_union_le _ _).trans (Nat.add_le_add hh (hp.ends A))

theorem full_witness (r : Returns G v g A) (ha : 2*s ≤ A.card) :
    ∃ U F, FullWitness G v s g U F := by
  obtain ⟨U,F,h,p,_⟩ := extract_paths r ha
  refine ⟨U,F,h.center,h.contained,h.sub,h.excess,h.small,?_,h.no_bridge⟩
  intro x hx
  obtain ⟨q,hq,hs⟩ := p x hx
  exact mem_filter.mpr ⟨mem_univ _,q.transfer (graphOf F)
    (fun e he ↦ (edge_iff h.sub _).mpr (hs e he)),by rwa [Walk.length_transfer]⟩

end LinearArboricity.Potential
