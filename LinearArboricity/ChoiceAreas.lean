import LinearArboricity.ChoiceThin

/-! Vertices relevant to one list or one path end. -/

open scoped Classical
open Finset SimpleGraph

namespace LinearArboricity.Cycles.Ranks

universe u

variable {V : Type u} [Fintype V] {n : ℕ} {A T : Fin n → SimpleGraph V} {x y : V}

noncomputable def around (T : Fin n → SimpleGraph V) (x : V) :=
  univ.biUnion fun j ↦ (T j).neighborFinset x

noncomputable def tips (G : SimpleGraph V) := univ.filter fun x ↦ 0 < G.degree x

theorem around_mem : y ∈ around T x ↔ ∃ j, (T j).Adj x y := by simp [around]

theorem around_symm : y ∈ around T x ↔ x ∈ around T y := by
  simp only [around_mem, SimpleGraph.adj_comm]

theorem around_count (sep : Pairwise fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet) (x : V) :
    (around T x).card = ∑ j, (T j).degree x := by
  have hd : (univ : Finset (Fin n)).toSet.PairwiseDisjoint (fun j ↦ (T j).neighborFinset x) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun y hi hj ↦ ?_
    exact Set.disjoint_left.mp (sep hij)
      (show s(x, y) ∈ (T i).edgeSet from ((T i).mem_neighborFinset _ _).mp hi)
      ((T j).mem_neighborFinset _ _ |>.mp hj)
  rw [around, card_biUnion hd]
  exact sum_congr rfl fun _ _ ↦ card_neighborFinset_eq_degree _ _

theorem around_bound (T : Fin n → SimpleGraph V) (x : V) :
    (around T x).card ≤ ∑ j, (T j).degree x :=
  card_biUnion_le.trans (sum_le_sum fun _ _ ↦ (card_neighborFinset_eq_degree _ _).le)

theorem tips_count (G : SimpleGraph V) : (tips G).card ≤ 2 * G.edgeFinset.card := by
  calc
    _ = ∑ _x ∈ tips G, 1 := by simp
    _ ≤ ∑ x ∈ tips G, G.degree x := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2
    _ ≤ ∑ x, G.degree x := sum_le_sum_of_subset (subset_univ _)
    _ = _ := G.sum_degrees_eq_twice_card_edges

theorem tips_column (T : Fin n → SimpleGraph V) (x : V) :
    (univ.filter fun j ↦ x ∈ tips (T j)).card ≤ ∑ j, (T j).degree x := by
  let S := univ.filter fun j ↦ x ∈ tips (T j)
  calc
    _ = ∑ _j ∈ S, 1 := by simp [S]
    _ ≤ ∑ j ∈ S, (T j).degree x :=
      sum_le_sum fun j hj ↦ (mem_filter.mp (mem_filter.mp hj).2).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem tips_of_mem {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeFinset) (hx : x ∈ e) :
    x ∈ tips G := by
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  exact mem_filter.mpr ⟨mem_univ _, (G.degree_pos_iff_exists_adj _).mpr ⟨y, mem_edgeFinset.mp he⟩⟩

end LinearArboricity.Cycles.Ranks
