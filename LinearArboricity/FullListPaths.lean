import LinearArboricity.FullListExpand
import LinearArboricity.Load

/-! Theorem 4.1 on the original vertices. A family of disjoint nontrivial
paths is the set of nontrivial components of a linear forest P. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {P D : SimpleGraph V} {n B : ℕ} {b α : ℝ}
    {L T : Fin n → SimpleGraph V}

/-- Each list is the simple graph with the listed unordered pairs as edges.
The total incidence bound in (ii) follows from (i) and (iii). -/
structure PathLists (P : SimpleGraph V) (L : Fin n → SimpleGraph V) (b α : ℝ) : Prop where
  paths : IsLinearForest P
  separate : Pairwise fun i j ↦ Disjoint (L i).edgeSet (L j).edgeSet
  ends : ∀ j x y, (L j).Adj x y → P.degree x = 1 ∧ P.degree y = 1 ∧ ¬P.Reachable x y
  lower : ∀ j, log b ^ 200 ≤ ((L j).edgeFinset.card : ℝ)
  upper : ∀ j, ((L j).edgeFinset.card : ℝ) ≤ b ^ 2
  atMostTwo : ∀ j x, (L j).degree x ≤ 2
  budget : ∀ x, load L x ≤ 1 - α

namespace Paths

noncomputable def contracted (P : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ P.Reachable x y ∧ P.degree x = 1 ∧ P.degree y = 1
  symm _ _ h := ⟨h.1.symm,h.2.1.symm,h.2.2.2,h.2.2.1⟩
  loopless _ h := h.1 rfl

lemma support (hp : IsLinearForest P) (x : V) :
    x ∈ (contracted P).support ↔ P.degree x = 1 := by
  constructor
  · rintro ⟨y,h⟩
    exact h.2.2.1
  · intro hx
    obtain ⟨y,⟨hne,hr,hy⟩,_⟩ := Dense.other_endpoint hp hx
    exact ⟨y,hne.symm,hr,hx,hy⟩

lemma matching (hp : IsLinearForest P) (x : V) : (contracted P).degree x ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  apply card_le_one_iff.mpr
  intro y z hy hz
  have a := (mem_neighborFinset _ _ _).mp hy
  have c := (mem_neighborFinset _ _ _).mp hz
  exact (Dense.other_endpoint hp a.2.2.1).unique ⟨a.1.symm,a.2.1,a.2.2.2⟩
    ⟨c.1.symm,c.2.1,c.2.2.2⟩

lemma locations (hp : IsLinearForest P) : Ends P (contracted P) id := by
  refine ⟨fun v ↦ ?_,fun x hx y hy hne hr ↦
    ⟨hne,hr,(support hp x).mp hx,(support hp y).mp hy⟩⟩
  have he : (univ.filter fun x ↦ x ∈ (contracted P).support ∧ id x = v) =
      ({v} : Finset V).filter fun x ↦ P.degree x = 1 := by
    ext
    simp [support hp,and_comm]
  rw [he]
  by_cases hv : P.degree v = 1
  · rw [hv]
    have hcard := card_filter_le ({v} : Finset V) (fun x ↦ P.degree x = 1)
    rw [card_singleton] at hcard
    omega
  · have hh : ({v} : Finset V).filter (fun x ↦ P.degree x = 1) = ∅ := by
      ext
      simp
      aesop
    rw [hh,card_empty,Nat.add_zero]
    exact hp.2 v

noncomputable local instance (priority := 2500) chosenDec (L : SimpleGraph V) :
    DecidableRel L.Adj := fun _ _ ↦ Classical.propDecidable _

lemma chosen_degree {M : SimpleGraph V} (a : DistinctPaths M D)
    (h : IsLinearForest (M ⊔ D)) (x : V) : D.degree x ≤ 1 := by
  by_cases hx : x ∈ M.support
  · obtain ⟨y,hy⟩ := hx
    have hs : insert y (D.neighborFinset x) ⊆ (M ⊔ D).neighborFinset x := by
      intro z hz
      rw [mem_neighborFinset,sup_adj]
      rcases mem_insert.mp hz with rfl | hz
      · exact .inl hy
      · exact .inr ((mem_neighborFinset _ _ _).mp hz)
    have hcard := (card_le_card hs).trans (h.2 x)
    rw [card_insert_of_notMem (fun hy' ↦ (a x y ((mem_neighborFinset _ _ _).mp hy')).2.2 hy),
      card_neighborFinset_eq_degree] at hcard
    omega
  · have he : D.neighborFinset x = ∅ := eq_empty_iff_forall_notMem.mpr
      fun y hy ↦ hx (a x y ((mem_neighborFinset _ _ _).mp hy)).1
    rw [← card_neighborFinset_eq_degree,he,card_empty]
    decide

lemma restore (h : PathLists P L b α) (a : Pick L D)
    (hl : IsLinearForest (contracted P ⊔ D)) : IsLinearForest (P ⊔ D) := by
  have t : DistinctPaths (contracted P) D := by
    intro x y he
    obtain ⟨j,hj⟩ := a.listed x y he
    obtain ⟨hx,hy,hn⟩ := h.ends j x y hj
    exact ⟨(support h.paths x).mpr hx,(support h.paths y).mpr hy,fun hp ↦ hn hp.2.1⟩
  simpa only [project_id] using (locations h.paths).expand t h.paths (chosen_degree t hl) hl

end Paths

omit [Fintype V] in
theorem Pick.enlarge (h : Pick T D) (hs : ∀ j, T j ≤ L j)
    (hl : Pairwise fun i j ↦ Disjoint (L i).edgeSet (L j).edgeSet) : Pick L D := by
  refine ⟨fun x y he ↦ ?_,fun i ↦ ?_⟩
  · obtain ⟨j,hj⟩ := h.listed x y he
    exact ⟨j,hs j hj⟩
  · obtain ⟨e,⟨he,hd⟩,hu⟩ := h.unique i
    refine ⟨e,⟨edgeSet_mono (hs i) he,hd⟩,?_⟩
    intro f
    induction f using Sym2.inductionOn with
    | _ x y =>
      rintro ⟨hx,hy⟩
      obtain ⟨j,hj⟩ := h.listed x y hy
      by_cases hji : j = i
      · subst j
        exact hu _ ⟨hj,hy⟩
      · exact (Set.disjoint_left.mp (hl hji) (hs j hj) hx).elim

end LinearArboricity.Cycles
