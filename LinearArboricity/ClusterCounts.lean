import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Local counts used in the cluster and extension arguments of v44. -/

open scoped Classical
open Finset

namespace LinearArboricity
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Number of neighbors of a vertex in a specified set. -/
noncomputable def degIn (U : Finset V) (x : V) : ℕ := (G.neighborFinset x ∩ U).card

/-- Count each cut edge from its unique endpoint in the specified set. -/
noncomputable def cutSize (U : Finset V) : ℕ := ∑ x ∈ U, (G.neighborFinset x \ U).card

lemma degIn_add_out (U : Finset V) (x : V) :
    degIn G U x + (G.neighborFinset x \ U).card = G.degree x :=
  card_inter_add_card_sdiff _ _

lemma degIn_le_card (U : Finset V) (x : V) : degIn G U x ≤ U.card :=
  card_le_card inter_subset_right

lemma degIn_mono {U W : Finset V} (h : U ⊆ W) (x : V) : degIn G U x ≤ degIn G W x :=
  card_le_card (inter_subset_inter (Subset.refl _) h)

lemma degIn_le_add_sdiff (U W : Finset V) (x : V) :
    degIn G U x ≤ degIn G W x + (U \ W).card := by
  have hs : G.neighborFinset x ∩ U ⊆ (G.neighborFinset x ∩ W) ∪ (U \ W) := by
    intro v hv
    obtain ⟨h, hu⟩ := mem_inter.mp hv
    by_cases hw : v ∈ W
    · exact mem_union_left _ (mem_inter.mpr ⟨h, hw⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hu, hw⟩)
  exact (card_le_card hs).trans (card_union_le _ _)

lemma degIn_eq_induce_degree (U : Finset V) (x : (U : Set V)) :
    degIn G U x = (G.induce (U : Set V)).degree x := by
  have h := (congrArg Finset.card (G.map_neighborFinset_induce x)).symm
  simp at h
  refine h.trans ?_
  congr 1
  exact Subsingleton.elim _ _

lemma sum_degIn_eq_twice_edges (U : Finset V) :
    ∑ x ∈ U, degIn G U x = 2 * (G.induce (U : Set V)).edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, ← Finset.sum_attach]
  exact sum_congr rfl fun x _ => degIn_eq_induce_degree G U x

lemma sum_degIn_add_cutSize {d : ℕ} (hreg : G.IsRegularOfDegree d) (U : Finset V) :
    ∑ x ∈ U, degIn G U x + cutSize G U = U.card * d := by
  rw [cutSize, ← sum_add_distrib]
  simp only [degIn_add_out, hreg.degree_eq, sum_const, smul_eq_mul]

lemma degIn_as_sum (U : Finset V) (x : V) :
    degIn G U x = ∑ y ∈ U, if G.Adj y x then 1 else 0 := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one, degIn]
  congr 1
  ext y
  simp [SimpleGraph.adj_comm, and_comm]

lemma out_sum_insert_add_degIn (U : Finset V) {w : V} (hw : w ∉ U) :
    ∑ y ∈ U, (G.neighborFinset y \ insert w U).card + degIn G U w = cutSize G U := by
  rw [degIn_as_sum, ← sum_add_distrib, cutSize]
  apply sum_congr rfl
  intro y _
  by_cases hadj : G.Adj y w
  · have hmem : w ∈ G.neighborFinset y \ U :=
      mem_sdiff.mpr ⟨(G.mem_neighborFinset y w).mpr hadj, hw⟩
    have herase : G.neighborFinset y \ insert w U = (G.neighborFinset y \ U).erase w := by
      ext z
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    rw [if_pos hadj, herase, card_erase_add_one hmem]
  · have heq : G.neighborFinset y \ insert w U = G.neighborFinset y \ U := by
      ext z
      by_cases hz : z = w
      · simp [hz, hadj]
      · simp [hz]
    rw [if_neg hadj, add_zero, heq]

lemma degIn_le_cutSize (U : Finset V) {w : V} (hw : w ∉ U) :
    degIn G U w ≤ cutSize G U := by
  rw [← out_sum_insert_add_degIn G U hw]
  exact Nat.le_add_left _ _

lemma cutSize_insert (U : Finset V) {w : V} (hw : w ∉ U) :
    cutSize G (insert w U) + 2 * degIn G U w = cutSize G U + G.degree w := by
  have heq : G.neighborFinset w \ insert w U = G.neighborFinset w \ U := by
    ext z
    by_cases hz : z = w
    · simp [hz]
    · simp [hz]
  rw [← out_sum_insert_add_degIn G U hw, cutSize, sum_insert hw, heq,
    ← degIn_add_out G U w]
  omega

end LinearArboricity
