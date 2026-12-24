import LinearArboricity.Lower

/-! Single-edge additions and available colors in §2.4 of v44. -/

open scoped Classical
open Finset

namespace LinearArboricity

universe u

variable {V : Type u} {q : ℕ}

def addEdge (G : SimpleGraph V) (x y : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}

theorem addEdge_adj (G : SimpleGraph V) (x y a b : V) :
    (addEdge G x y).Adj a b ↔
      G.Adj a b ∨ (a = x ∧ b = y ∨ a = y ∧ b = x) ∧ x ≠ y := by
  rw [addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  apply or_congr_right
  apply and_congr_right
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rfl
  · exact ne_comm

def insertColor (F : Fin q → SimpleGraph V) (i : Fin q) (x y : V) (j : Fin q) :
    SimpleGraph V :=
  if j = i then addEdge (F j) x y else F j

theorem insertColor_adj (F : Fin q → SimpleGraph V) (i : Fin q) (x y : V)
    (j : Fin q) (a b : V) :
    (insertColor F i x y j).Adj a b ↔
      (F j).Adj a b ∨ j = i ∧ (a = x ∧ b = y ∨ a = y ∧ b = x) ∧ x ≠ y := by
  by_cases hj : j = i <;> simp [insertColor, hj, addEdge_adj]

variable {G : SimpleGraph V} {x y : V}

/-- The new edge joins different components, so it is a bridge. A cycle
avoiding the bridge would already be present in the original forest. -/
theorem acyclic_addEdge (ha : G.IsAcyclic) (hxy : ¬ G.Reachable x y) :
    (addEdge G x y).IsAcyclic := by
  have hne : x ≠ y := by
    rintro rfl
    exact hxy SimpleGraph.Reachable.rfl
  have hb : (addEdge G x y).IsBridge s(x, y) := by
    refine SimpleGraph.isBridge_iff.mpr ⟨?_, fun hr ↦ hxy (hr.mono ?_)⟩
    · exact (addEdge_adj G x y _ _).mpr (.inr ⟨.inl ⟨rfl, rfl⟩, hne⟩)
    · intro a b h
      exact h.1.resolve_right h.2
  intro v p hp
  have hmiss := (SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mp hb).2 p hp
  apply ha (p.transfer G ?_) (hp.transfer _)
  intro e he
  have hedge := p.edges_subset_edgeSet he
  rw [addEdge, SimpleGraph.edgeSet_sup, Set.mem_union] at hedge
  apply hedge.resolve_right
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  exact fun h ↦ hmiss ((Set.mem_singleton_iff.mp h.1) ▸ he)

variable [Fintype V] {F : Fin q → SimpleGraph V}

theorem degree_addEdge_left (hne : x ≠ y) (hn : ¬ G.Adj x y) :
    (addEdge G x y).degree x = G.degree x + 1 := by
  have h : (addEdge G x y).neighborFinset x = insert y (G.neighborFinset x) := by
    ext w
    simp [addEdge_adj, hne, or_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_insert_of_notMem,
    SimpleGraph.card_neighborFinset_eq_degree]
  simpa using hn

theorem degree_addEdge_right (hne : x ≠ y) (hn : ¬ G.Adj x y) :
    (addEdge G x y).degree y = G.degree y + 1 := by
  have h : addEdge G x y = addEdge G y x := by rw [addEdge, Sym2.eq_swap, addEdge]
  rw [h, degree_addEdge_left hne.symm (fun h ↦ hn h.symm)]

theorem degree_addEdge_of_ne {w : V} (hx : w ≠ x) (hy : w ≠ y) :
    (addEdge G x y).degree w = G.degree w := by
  have h : (addEdge G x y).neighborFinset w = G.neighborFinset w := by
    ext a
    simp [addEdge_adj, hx, hy]
  exact congrArg Finset.card h

/-- Attach an isolated vertex x at an available vertex y. -/
theorem IsLinearForest.addEdge (h : IsLinearForest G) (hne : x ≠ y)
    (hx : G.degree x = 0) (hy : G.degree y ≤ 1) :
    IsLinearForest (addEdge G x y) := by
  have hr : ¬ G.Reachable x y := by
    rintro ⟨p⟩
    have hpos := (G.degree_pos_iff_exists_adj x).mpr
      ⟨_, p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)⟩
    omega
  have hn : ¬ G.Adj x y := fun hxy ↦ hr hxy.reachable
  refine ⟨acyclic_addEdge h.1 hr, fun w ↦ ?_⟩
  by_cases hw : w = x
  · rw [hw, degree_addEdge_left hne hn, hx]
    decide
  by_cases hw' : w = y
  · rw [hw', degree_addEdge_right hne hn]
    omega
  rw [degree_addEdge_of_ne hw hw']
  exact h.2 w

theorem Partitions.insertColor (h : Partitions G F) (i : Fin q) {x y : V}
    (hne : x ≠ y) (hn : ¬ G.Adj x y) (hx : (F i).degree x = 0)
    (hy : (F i).degree y ≤ 1) :
    Partitions (addEdge G x y) (insertColor F i x y) := by
  refine ⟨fun j ↦ ?_, fun j a b hab ↦ ?_, fun a b ↦ ?_⟩
  · by_cases hj : j = i
    · subst j
      simpa [LinearArboricity.insertColor] using (h.1 i).addEdge hne hx hy
    · simpa [LinearArboricity.insertColor, hj] using h.1 j
  · rw [insertColor_adj] at hab
    exact (addEdge_adj G x y _ _).mpr (hab.imp (fun h' ↦ h.2.1 j h') And.right)
  · rw [addEdge_adj]
    simp_rw [insertColor_adj]
    have hnot : (a = x ∧ b = y ∨ a = y ∧ b = x) → ¬ G.Adj a b := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hn
      · exact fun hba ↦ hn hba.symm
    constructor
    · rintro (hab | hab)
      · obtain ⟨j, hj, hj'⟩ := (h.2.2 a b).mp hab
        refine ⟨j, .inl hj, fun k hk ↦ ?_⟩
        exact hj' k (hk.resolve_right fun he ↦ hnot he.2.1 hab)
      · refine ⟨i, .inr ⟨rfl, hab⟩, fun k hk ↦ ?_⟩
        exact (hk.resolve_left fun he ↦ hnot hab.1 (h.2.1 k he)).1
    · rintro ⟨j, hj, _⟩
      exact hj.imp (fun h' ↦ h.2.1 j h') And.right

/-- In Step 4 the degree at a center is at most 2q − 1. -/
theorem Partitions.exists_available (h : Partitions G F) (w : V)
    (hw : G.degree w < 2 * q) : ∃ i, (F i).degree w ≤ 1 := by
  by_contra! hnone
  apply hw.not_ge
  calc
    2 * q = ∑ _i : Fin q, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i, (F i).degree w := sum_le_sum fun i _ ↦ hnone i
    _ = G.degree w := (h.degree_eq_sum w).symm

/-- At degree 2q − 1 the available color occurs once and every other color
occurs twice. -/
theorem Partitions.full_degree (h : Partitions G F) (w : V)
    (hw : G.degree w + 1 = 2 * q) :
    ∃ i, (F i).degree w = 1 ∧ ∀ j, j ≠ i → (F j).degree w = 2 := by
  obtain ⟨i, hi⟩ := h.exists_available w (by omega)
  let deficit (j : Fin q) := 2 - (F j).degree w
  have hsum : ∑ j, deficit j = 1 := by
    unfold deficit
    rw [sum_tsub_distrib _ (fun j _ ↦ (h.1 j).2 w), ← h.degree_eq_sum,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rw [← add_sum_erase _ _ (mem_univ i)] at hsum
  have hdef : deficit i ≥ 1 := by unfold deficit; omega
  have hrest : ∑ j ∈ univ.erase i, deficit j = 0 := by omega
  have hone : deficit i = 1 := by omega
  unfold deficit at hone
  refine ⟨i, by omega, fun j hj ↦ ?_⟩
  have hzero := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ Nat.zero_le (deficit j))).mp
    hrest j (mem_erase.mpr ⟨hj, mem_univ _⟩)
  have hle := (h.1 j).2 w
  unfold deficit at hzero
  omega

/-- For a set O of odd colors smaller than the set S of star centers,
either an available color lies outside O, or some color in O is available
at two distinct centers. These are the two cases in Step 4. -/
theorem Partitions.available_cases (h : Partitions G F) (S : Finset V)
    (O : Finset (Fin q)) (hcard : O.card < S.card) (hdeg : ∀ w ∈ S, G.degree w < 2 * q) :
    (∃ w ∈ S, ∃ i ∉ O, (F i).degree w ≤ 1) ∨
    (∃ w ∈ S, ∃ w' ∈ S, w ≠ w' ∧ ∃ i ∈ O,
      (F i).degree w ≤ 1 ∧ (F i).degree w' ≤ 1) := by
  have hav : ∀ w ∈ S, ∃ i, (F i).degree w ≤ 1 :=
    fun w hw ↦ h.exists_available w (hdeg w hw)
  obtain ⟨v, hv⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  obtain ⟨i, _⟩ := hav v hv
  letI : Nonempty (Fin q) := ⟨i⟩
  choose! c hc using hav
  by_cases ho : Set.MapsTo c S O
  · obtain ⟨w, hw, w', hw', hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard ho
    refine .inr ⟨w, hw, w', hw', hne, c w, ho hw, hc w hw, ?_⟩
    rw [heq]
    exact hc w' hw'
  · have hnot : ¬ ∀ w ∈ S, c w ∈ O := ho
    push_neg at hnot
    obtain ⟨w, hw, hcw⟩ := hnot
    exact .inl ⟨w, hw, c w, hcw, hc w hw⟩

end LinearArboricity
