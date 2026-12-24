import LinearArboricity.DenseFrame

/-! Edges within the exceptional set X, v44 §5, lines 1545–1547. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H J : SimpleGraph V} {q m : ℕ} {X : Finset V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V}

def Matchings (J : SimpleGraph V) (F : Fin q → SimpleGraph V) (T I : Fin q → Finset V) : Prop :=
  Partitions J F ∧ ∀ i v, (F i).degree v ≤ 1 ∧ (v ∈ T i ∪ I i → (F i).degree v = 0)

noncomputable def forbidden (F : Fin q → SimpleGraph V) (T I : Fin q → Finset V) (x : V) :
    Finset (Fin q) :=
  (univ.filter fun i => x ∈ T i ∪ I i) ∪ (univ.filter fun i => 0 < (F i).degree x)

lemma card_forbidden (hp : Partitions J F) (T I : Fin q → Finset V) (x : V) :
    (forbidden F T I x).card ≤ load T I x + J.degree x := by
  apply (card_union_le _ _).trans
  refine Nat.add_le_add (by simp [load]) ?_
  let B := univ.filter fun i => 0 < (F i).degree x
  calc
    B.card = ∑ _ ∈ B, 1 := by simp
    _ ≤ ∑ i ∈ B, (F i).degree x := sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ ∑ i, (F i).degree x := sum_le_sum_of_subset (subset_univ B)
    _ = _ := (hp.degree_eq_sum x).symm

lemma Matchings.extend {x y : V} (hp : Matchings J F T I) (hn : ¬ J.Adj x y)
    (hne : x ≠ y) (i : Fin q) (hi : i ∉ forbidden F T I x ∪ forbidden F T I y) :
    Matchings (addEdge J x y) (insertColor F i x y) T I := by
  simp only [forbidden, mem_union, mem_filter, mem_univ, true_and, not_or] at hi
  have hx := Nat.eq_zero_of_not_pos hi.1.2
  have hy := Nat.eq_zero_of_not_pos hi.2.2
  refine ⟨hp.1.insertColor i hne hn hx (by omega), fun j v => ?_⟩
  by_cases hj : j = i
  · subst j
    rw [show insertColor F i x y i = addEdge (F i) x y by simp [insertColor]]
    have hni : ¬ (F i).Adj x y := fun h => hn (hp.1.2.1 i h)
    by_cases hv : v = x
    · subst v
      rw [degree_addEdge_left hne hni, hx]
      exact ⟨le_rfl, fun h => False.elim (not_or.mpr hi.1.1 (mem_union.mp h))⟩
    by_cases hv' : v = y
    · subst v
      rw [degree_addEdge_right hne hni, hy]
      exact ⟨le_rfl, fun h => False.elim (not_or.mpr hi.2.1 (mem_union.mp h))⟩
    rw [degree_addEdge_of_ne hv hv']
    exact hp.2 i v
  · rw [show insertColor F i x y j = F j by simp [insertColor, hj]]
    exact hp.2 j v

private lemma extend_inside {J : SimpleGraph V} {F : Fin q → SimpleGraph V}
    (hm : X.card ≤ m) (hq : 4 * m < q) (hl : ∀ x ∈ X, load T I x ≤ m)
    (hp : Matchings J F T I) (hj : J ≤ interior H X) :
    ∃ K : Fin q → SimpleGraph V, Matchings (interior H X) K T I := by
  by_cases heq : J = interior H X
  · exact ⟨F, heq ▸ hp⟩
  obtain ⟨x, y, hxy, hn⟩ : ∃ x y, (interior H X).Adj x y ∧ ¬ J.Adj x y := by
    by_contra! h
    exact heq (le_antisymm hj (fun a b => h a b))
  have hb (v) (hv : v ∈ X) : (forbidden F T I v).card ≤ 2 * m := by
    have hs : J.degree v ≤ X.card := card_le_card fun w hw =>
      (hj ((J.mem_neighborFinset v w).mp hw)).2.2
    have := card_forbidden hp.1 T I v
    have := hl v hv
    omega
  have he : (forbidden F T I x ∪ forbidden F T I y).card < (univ : Finset (Fin q)).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_union_le (forbidden F T I x) (forbidden F T I y)
    have := hb x hxy.2.1
    have := hb y hxy.2.2
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card he
  exact extend_inside hm hq hl (hp.extend hn hxy.ne i hi) (add_edge_le hj hxy)
termination_by (interior H X).edgeFinset.card - J.edgeFinset.card
decreasing_by
  have hlt : J < addEdge J x y := by
    refine lt_of_le_not_ge le_sup_left fun h => hn (h ?_)
    exact (addEdge_adj J x y x y).mpr (.inr ⟨.inl ⟨rfl, rfl⟩, hxy.ne⟩)
  have := card_lt_card (SimpleGraph.edgeFinset_strict_mono hlt)
  have := card_le_card (SimpleGraph.edgeFinset_mono (add_edge_le hj hxy))
  omega

theorem match_inside (H : SimpleGraph V) (hm : X.card ≤ m) (hq : 4 * m < q)
    (hl : ∀ x ∈ X, load T I x ≤ m) :
    ∃ F : Fin q → SimpleGraph V, Matchings (interior H X) F T I := by
  refine extend_inside hm hq hl (J := ⊥) (F := fun _ => ⊥) ?_ bot_le
  have hz (P : SimpleGraph V) (h : P = ⊥) (v : V) : P.degree v = 0 := by
    apply Nat.eq_zero_of_not_pos
    rw [SimpleGraph.degree_pos_iff_exists_adj]
    simp [h]
  refine ⟨⟨fun _ => ⟨SimpleGraph.isAcyclic_bot, fun v => (hz _ rfl v).trans_le (Nat.zero_le _)⟩,
    fun _ => le_rfl, ?_⟩, fun _ v => ⟨(hz _ rfl v).trans_le (Nat.zero_le _), fun _ => hz _ rfl v⟩⟩
  intro x y
  simp

end LinearArboricity.Dense
