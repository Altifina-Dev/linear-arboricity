import LinearArboricity.ChoiceFinal
import LinearArboricity.DenseCycleGraph
import LinearArboricity.DenseForest
import LinearArboricity.Recolor

/-! Expanding the fixed matching edges to paths in §§4 and 6.
Two distinct ends can be placed at the same vertex of a trivial path. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Cycles.Paths

universe u v

variable {V : Type u} {U : Type v} {P : SimpleGraph V} {M D : SimpleGraph U} {f : U → V}

/-- Insert edges between the vertices that carry the two chosen ends. -/
def project (f : U → V) (D : SimpleGraph U) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ x y, D.Adj x y ∧ f x = a ∧ f y = b
  symm _ _ h := by
    obtain ⟨hne,x,y,he,hx,hy⟩ := h
    exact ⟨hne.symm,y,x,he.symm,hy,hx⟩
  loopless _ h := h.1 rfl

def DistinctPaths (M D : SimpleGraph U) : Prop :=
  ∀ x y, D.Adj x y → x ∈ M.support ∧ y ∈ M.support ∧ ¬M.Adj x y

lemma project_id (D : SimpleGraph U) : project id D = D := by
  ext x y
  exact ⟨by rintro ⟨_,u,v,he,rfl,rfl⟩; exact he, fun h ↦ ⟨h.ne,x,y,h,rfl,rfl⟩⟩

lemma project_add (f : U → V) (D : SimpleGraph U) (x y : U) (hn : f x ≠ f y) :
    project f (addEdge D x y) = addEdge (project f D) (f x) (f y) := by
  ext a b
  rw [addEdge_adj]
  constructor
  · rintro ⟨hn',u,v,he,rfl,rfl⟩
    rcases (addEdge_adj _ _ _ _ _).mp he with he | ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩
    · exact .inl ⟨hn',u,v,he,rfl,rfl⟩
    · exact .inr ⟨Or.inl ⟨rfl,rfl⟩,hn⟩
    · exact .inr ⟨Or.inr ⟨rfl,rfl⟩,hn⟩
  · have e : (addEdge D x y).Adj x y :=
      (addEdge_adj _ _ _ _ _).mpr (.inr ⟨.inl ⟨rfl,rfl⟩,ne_of_apply_ne f hn⟩)
    rintro (⟨hne,u,v,he,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩)
    · exact ⟨hne,u,v,(addEdge_adj _ _ _ _ _).mpr (.inl he),rfl,rfl⟩
    · exact ⟨hn,x,y,e,rfl,rfl⟩
    · exact ⟨hn.symm,y,x,e.symm,rfl,rfl⟩

lemma sup_add (P D : SimpleGraph V) (x y : V) :
    P ⊔ addEdge D x y = addEdge (P ⊔ D) x y := by
  simp only [addEdge,sup_assoc]

variable [Fintype V] [Fintype U]

noncomputable local instance (priority := 2500) adjDec (L : SimpleGraph V) :
    DecidableRel L.Adj := fun _ _ ↦ Classical.propDecidable _

/-- End names in the support of M represent their locations in P.
Unused vertices of U may be left outside the support. -/
structure Ends (P : SimpleGraph V) (M : SimpleGraph U) (f : U → V) : Prop where
  room : ∀ a, P.degree a + (univ.filter fun x ↦ x ∈ M.support ∧ f x = a).card ≤ 2
  paired : ∀ x ∈ M.support, ∀ y ∈ M.support, x ≠ y → P.Reachable (f x) (f y) → M.Adj x y

omit [Fintype V] [Fintype U] in
lemma DistinctPaths.sub (a : DistinctPaths M D) {T : SimpleGraph U} (ht : T ≤ D) :
    DistinctPaths M T := fun x y he ↦ a x y (ht he)

lemma Ends.reach (s : Ends P M f) (a : DistinctPaths M D)
    {x y : U} (hx : x ∈ M.support) (hy : y ∈ M.support)
    (hr : (P ⊔ project f D).Reachable (f x) (f y)) :
    (M ⊔ D).Reachable x y := by
  have step (i j : U) (hi : i ∈ M.support) (hj : j ∈ M.support)
      (hij : P.Reachable (f i) (f j)) : (M ⊔ D).Reachable i j := by
    by_cases h : i = j
    · exact h ▸ Reachable.rfl
    exact (s.paired i hi j hj h hij).reachable.mono le_sup_left
  have aux (b : V) (h : (P ⊔ project f D).Reachable (f x) b) :
      ∃ z ∈ M.support, (M ⊔ D).Reachable x z ∧ P.Reachable (f z) b := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨x,hx,.rfl,.rfl⟩
    | @tail c d _ hcd ih =>
      obtain ⟨z,hz,hxz,hzc⟩ := ih
      rcases (sup_adj _ _ _ _).mp hcd with he | ⟨_,i,j,hij,rfl,rfl⟩
      · exact ⟨z,hz,hxz,hzc.trans he.reachable⟩
      · obtain ⟨hi,hj,_⟩ := a i j hij
        exact ⟨j,hj,(hxz.trans (step z i hz hi hzc)).trans (hij.reachable.mono le_sup_right),.rfl⟩
  obtain ⟨z,hz,hxz,hzy⟩ := aux _ hr
  exact hxz.trans (step z y hz hy hzy)

lemma Ends.degree (s : Ends P M f) (a : DistinctPaths M D)
    (hd : ∀ x, D.degree x ≤ 1) (v : V) : (P ⊔ project f D).degree v ≤ 2 := by
  let S := univ.filter fun x ↦ x ∈ M.support ∧ f x = v
  let N := fun x ↦ (D.neighborFinset x).image f
  have hs : (P ⊔ project f D).neighborFinset v ⊆ P.neighborFinset v ∪ S.biUnion N := by
    intro w hw
    rcases (sup_adj _ _ _ _).mp ((mem_neighborFinset _ _ _).mp hw) with h | ⟨_,x,y,h,hx,hy⟩
    · exact mem_union_left _ ((mem_neighborFinset _ _ _).mpr h)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(a x y h).1,hx⟩,
        mem_image.mpr ⟨y,(mem_neighborFinset _ _ _).mpr h,hy⟩⟩)
  have hc : (S.biUnion N).card ≤ S.card := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _x ∈ S, 1 := sum_le_sum fun x _ ↦ card_image_le.trans (hd x)
      _ = _ := by simp
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left hc _).trans (s.room _)))

lemma Ends.acyclic {D : SimpleGraph U} (s : Ends P M f) (a : DistinctPaths M D)
    (hp : P.IsAcyclic) (hd : (M ⊔ D).IsAcyclic) : (P ⊔ project f D).IsAcyclic := by
  by_cases he : ∃ x y, D.Adj x y
  · obtain ⟨x,y,hxy⟩ := he
    let T := eraseEdge D x y
    have ht : T ≤ D := eraseEdge_le _ _ _
    have hl : T.edgeFinset.card < D.edgeFinset.card := by
      refine card_lt_card ⟨edgeFinset_mono ht,fun h ↦ eraseEdge_missing D x y ?_⟩
      exact mem_edgeFinset.mp (h (mem_edgeFinset.mpr (show s(x,y) ∈ D.edgeSet from hxy)))
    have ih := s.acyclic (D := T) (a.sub ht) hp (hd.anti (sup_le_sup_left ht M))
    obtain ⟨hx,hy,hn⟩ := a x y hxy
    have hne : f x ≠ f y := by
      intro h
      exact hn (s.paired x hx y hy hxy.ne (h ▸ Reachable.rfl))
    have hr : ¬(M ⊔ T).Reachable x y := by
      apply Dense.Template.no_reach_of_acyclic_add _ hxy.ne
      · rw [sup_adj]
        exact not_or.mpr ⟨hn,eraseEdge_missing _ _ _⟩
      · rw [← sup_add,show addEdge T x y = D from add_eraseEdge hxy]
        exact hd
    rw [← add_eraseEdge hxy,project_add _ _ _ _ hne,sup_add]
    exact acyclic_addEdge ih (fun h ↦ hr (s.reach (a.sub ht) hx hy h))
  · have hl : P ⊔ project f D ≤ P := by
      refine sup_le le_rfl ?_
      rintro x y ⟨_,i,j,h,_⟩
      exact (he ⟨i,j,h⟩).elim
    exact hp.anti hl
termination_by D.edgeFinset.card
decreasing_by exact hl

theorem Ends.expand (s : Ends P M f) (a : DistinctPaths M D)
    (hp : IsLinearForest P) (hd : ∀ x, D.degree x ≤ 1) (hl : IsLinearForest (M ⊔ D)) :
    IsLinearForest (P ⊔ project f D) := ⟨s.acyclic a hp.1 hl.1,s.degree a hd⟩

end LinearArboricity.Cycles.Paths
