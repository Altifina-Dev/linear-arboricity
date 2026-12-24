import LinearArboricity.Basic

/-!
# Lower bounds from §1 of v44

Partitioning the neighbours of each vertex gives the general degree bound.
In a nonempty linear forest some vertex has degree less than two. The degree
sum then gives the strict edge bound needed for positive regular degree.
-/

open scoped Classical
open Finset

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {q d : ℕ}
  {F : Fin q → SimpleGraph V}

/-- Every neighbour belongs to exactly one colour class. -/
theorem Partitions.degree_eq_sum (hp : Partitions G F) (v : V) :
    G.degree v = ∑ i, (F i).degree v := by
  have hcov : G.neighborFinset v = univ.biUnion (fun i ↦ (F i).neighborFinset v) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, mem_biUnion, mem_univ, true_and]
    exact ⟨fun h ↦ ((hp.2.2 v w).mp h).exists, fun ⟨i, hi⟩ ↦ hp.2.1 i hi⟩
  have hdis : (univ : Finset (Fin q)).toSet.PairwiseDisjoint
      (fun i ↦ (F i).neighborFinset v) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro w hi hj
    simp only [SimpleGraph.mem_neighborFinset] at hi hj
    exact hij (((hp.2.2 v w).mp (hp.2.1 i hi)).unique hi hj)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hcov, card_biUnion hdis]
  simp only [SimpleGraph.card_neighborFinset_eq_degree]

theorem HasPartition.degree_le (hp : HasPartition G q) (v : V) :
    G.degree v ≤ 2 * q := by
  obtain ⟨F, hF⟩ := hp
  calc
    G.degree v = ∑ i, (F i).degree v := hF.degree_eq_sum v
    _ ≤ ∑ _i : Fin q, 2 := sum_le_sum fun i _ ↦ (hF.1 i).2 v
    _ = 2 * q := by simp [Nat.mul_comm]

theorem HasPartition.maxDegree_le (hp : HasPartition G q) : G.maxDegree ≤ 2 * q :=
  G.maxDegree_le_of_forall_degree_le _ hp.degree_le

/-- The general lower bound is the ceiling of half the maximum degree. -/
theorem HasPartition.lower (hp : HasPartition G q) : (G.maxDegree + 1) / 2 ≤ q := by
  have := hp.maxDegree_le
  omega

/-- A tree component is either a singleton or has a leaf. In both cases its
chosen vertex has the same degree in the ambient graph. -/
theorem exists_degree_lt_two_of_acyclic [Nonempty V] (ha : G.IsAcyclic) :
    ∃ v, G.degree v < 2 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let C := G.connectedComponentMk v
  have ht := ha.isTree_connectedComponent C
  have hsmall : ∃ w : C, C.toSimpleGraph.degree w < 2 := by
    cases subsingleton_or_nontrivial C with
    | inl h =>
      let w : C := ⟨v, rfl⟩
      have hdeg := C.toSimpleGraph.degree_lt_card_verts w
      have hcard := Fintype.card_le_one_iff_subsingleton.mpr h
      exact ⟨w, by omega⟩
    | inr h =>
      obtain ⟨w, hw⟩ := ht.exists_vert_degree_one_of_nontrivial
      exact ⟨w, by omega⟩
  obtain ⟨w, hw⟩ := hsmall
  have hsub : G.neighborSet w.val ⊆ C.supp :=
    fun _ hadj ↦ (C.mem_supp_congr_adj hadj).mp w.property
  refine ⟨w.val, ?_⟩
  rw [← SimpleGraph.degree_induce_of_neighborSet_subset (v := w) hsub]
  exact hw

/-- A linear forest on n vertices has at most n − 1 edges, with truncated
subtraction also covering the empty vertex type. -/
theorem IsLinearForest.card_edgeFinset_le (h : IsLinearForest G) :
    G.edgeFinset.card ≤ Fintype.card V - 1 := by
  cases isEmpty_or_nonempty V with
  | inl hV =>
    have := G.sum_degrees_eq_twice_card_edges
    have hzero : (∑ w, G.degree w) = 0 := by simp
    rw [hzero] at this
    omega
  | inr hV =>
    obtain ⟨v, hv⟩ := exists_degree_lt_two_of_acyclic h.1
    have hlt : ∑ w, G.degree w < ∑ _w : V, 2 :=
      sum_lt_sum (fun w _ ↦ h.2 w) ⟨v, mem_univ _, hv⟩
    rw [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul] at hlt
    omega

theorem Partitions.card_edgeFinset_eq_sum (hp : Partitions G F) :
    G.edgeFinset.card = ∑ i, (F i).edgeFinset.card := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← G.sum_degrees_eq_twice_card_edges, mul_sum]
  simp_rw [hp.degree_eq_sum, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact sum_comm

theorem HasPartition.card_edgeFinset_le (hp : HasPartition G q) :
    G.edgeFinset.card ≤ q * (Fintype.card V - 1) := by
  obtain ⟨F, hF⟩ := hp
  calc
    G.edgeFinset.card = ∑ i, (F i).edgeFinset.card := hF.card_edgeFinset_eq_sum
    _ ≤ ∑ _i : Fin q, (Fintype.card V - 1) :=
      sum_le_sum fun i _ ↦ (hF.1 i).card_edgeFinset_le
    _ = q * (Fintype.card V - 1) := by simp

/-- Positive regular degree forces strictly more than half that many classes. -/
theorem HasPartition.regular_lower [Nonempty V] (hp : HasPartition G q)
    (hreg : ∀ v, G.degree v = d) (hd : 0 < d) : d / 2 + 1 ≤ q := by
  by_contra h
  have hq : 2 * q ≤ d := by omega
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have : d * Fintype.card V < d * Fintype.card V := by
    calc
      d * Fintype.card V = ∑ v, G.degree v := by simp [hreg, Nat.mul_comm]
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
      _ ≤ 2 * (q * (Fintype.card V - 1)) := Nat.mul_le_mul_left _ hp.card_edgeFinset_le
      _ = 2 * q * (Fintype.card V - 1) := (Nat.mul_assoc _ _ _).symm
      _ ≤ d * (Fintype.card V - 1) := Nat.mul_le_mul_right _ hq
      _ < d * Fintype.card V := Nat.mul_lt_mul_of_pos_left (by omega) hd
  exact lt_irrefl _ this

end LinearArboricity
