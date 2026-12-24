import LinearArboricity.FullListExpand
import LinearArboricity.FullListMatching

/-! The two ends of a trivial path are distinct. A nontrivial path has
one end at each vertex of degree one, and none at its internal vertices. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Cycles.Paths

universe u

variable {V : Type u} [Fintype V] {P : SimpleGraph V}

abbrev End (P : SimpleGraph V) := Σ v : V, Fin (2 - P.degree v)

def loc (x : End P) : V := x.1

def partners (P : SimpleGraph V) : SimpleGraph (End P) where
  Adj x y := x ≠ y ∧ P.Reachable x.1 y.1
  symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless _ h := h.1 rfl

noncomputable def piece (P : SimpleGraph V) (c : P.ConnectedComponent) :=
  univ.filter fun x : End P ↦ x.1 ∈ c.supp

lemma fiber (P : SimpleGraph V) (v : V) :
    (univ.filter fun x : End P ↦ loc x = v).card = 2 - P.degree v := by
  simp only [card_eq_sum_ones,sum_filter,Fintype.sum_sigma,loc]
  rw [sum_eq_single v]
  · simp
  · intro y _ hne
    simp [hne]
  · simp

lemma two (hp : IsLinearForest P) (c : P.ConnectedComponent) :
    (piece P c).card = 2 := by
  have he := sum_card_fiberwise_eq_card_filter univ c.supp.toFinset (loc (P := P))
  rw [sum_subtype _ (fun v => Set.mem_toFinset (s := c.supp) (a := v))] at he
  simp_rw [fiber,Set.mem_toFinset] at he
  exact he.symm.trans (Dense.component_deficit hp c)

lemma neighbors (x : End P) :
    (partners P).neighborFinset x = (piece P (P.connectedComponentMk x.1)).erase x := by
  ext y
  simp only [mem_neighborFinset,mem_erase,piece,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    exact ⟨h.1.symm,ConnectedComponent.sound h.2.symm⟩
  · rintro ⟨hne,hr⟩
    exact ⟨hne.symm,(P.connectedComponentMk x.1).reachable_of_mem_supp rfl hr⟩

lemma one (hp : IsLinearForest P) (x : End P) : (partners P).degree x = 1 := by
  have hx : x ∈ piece P (P.connectedComponentMk x.1) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [← card_neighborFinset_eq_degree,neighbors,card_erase_of_mem hx,two hp]

lemma active (hp : IsLinearForest P) (x : End P) : x ∈ (partners P).support := by
  have h := one hp x
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨y,hy⟩ := card_pos.mp (h.symm ▸ (by decide : 0 < 1))
  exact ⟨y,(mem_neighborFinset _ _ _).mp hy⟩

lemma arranged (hp : IsLinearForest P) : Ends P (partners P) loc := by
  refine ⟨fun v ↦ ?_,fun _ _ _ _ hn hr ↦ ⟨hn,hr⟩⟩
  have he : (univ.filter fun x : End P ↦ x ∈ (partners P).support ∧ loc x = v) =
      univ.filter fun x : End P ↦ loc x = v := by
    ext x
    simp [active hp]
  rw [he,fiber]
  have := hp.2 v
  omega

variable {U : Type u} [Fintype U] {M D : SimpleGraph U} {f : U → V}

/-- No two joins collapse to a single edge when trivial paths are restored. -/
lemma Ends.injective (s : Ends P M f) (a : DistinctPaths M D)
    (hd : (M ⊔ D).IsAcyclic) : Set.InjOn (Sym2.map f) D.edgeSet := by
  intro e he g hg heq
  induction e using Sym2.inductionOn with
  | _ x y =>
    induction g using Sym2.inductionOn with
    | _ v w =>
      by_contra hn
      let T := eraseEdge D x y
      obtain ⟨hx,hy,hnot⟩ := a x y he
      have hxy : D.Adj x y := he
      have hne : f x ≠ f y := by
        intro h
        exact hnot (s.paired x hx y hy hxy.ne (h ▸ Reachable.rfl))
      have hr : ¬(M ⊔ T).Reachable x y := by
        apply Dense.Template.no_reach_of_acyclic_add _ hxy.ne
        · rw [sup_adj]
          exact not_or.mpr ⟨hnot,eraseEdge_missing _ _ _⟩
        · rw [← sup_add,show addEdge T x y = D from add_eraseEdge hxy]
          exact hd
      have he' : (project f T).Adj (f x) (f y) := by
        have h : T.Adj v w := (eraseEdge_adj _ _ _ _ _).mpr ⟨hg,fun e ↦ hn e.symm⟩
        refine ⟨hne,?_⟩
        rcases Sym2.eq_iff.mp heq with heq | heq
        · exact ⟨v,w,h,heq.1.symm,heq.2.symm⟩
        · exact ⟨w,v,h.symm,heq.1.symm,heq.2.symm⟩
      exact hr (s.reach (a.sub (eraseEdge_le _ _ _)) hx hy (he'.reachable.mono le_sup_right))

end LinearArboricity.Cycles.Paths
