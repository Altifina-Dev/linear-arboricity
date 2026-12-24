import LinearArboricity.ChoiceTriple

/-! Weighted degrees of vertices of the hypergraph of joins. -/

open scoped Classical
open Finset SimpleGraph

namespace LinearArboricity.Cycles.Nibble

attribute [local instance 2500] pointDec

universe u

variable {V : Type u} [Fintype V] {n : ℕ}

noncomputable def star (A : Fin n → SimpleGraph V) (x : Point V n) :=
  (triples A).filter fun e ↦ x ∈ vertices e

theorem label_weight (A : Fin n → SimpleGraph V) (w : Fin n → ℝ) (j : Fin n) :
    ∑ e ∈ star A (Sum.inl j), w e.1 = w j * (A j).edgeFinset.card := by
  have he : (star A (Sum.inl j)).card = (A j).edgeFinset.card := label_degree _ _
  rw [← he, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun e he ↦ congrArg w (label_mem.mp (mem_filter.mp he).2).symm

theorem path_weight (A : Fin n → SimpleGraph V) (w : Fin n → ℝ) (x : V) :
    ∑ e ∈ star A (Sum.inr x), w e.1 = ∑ j, w j * (A j).degree x := by
  have he (j) : w j * (A j).degree x =
      ∑ e ∈ (A j).edgeFinset.filter (fun e ↦ x ∈ e), w j := by
    rw [sum_const, nsmul_eq_mul, ← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree, mul_comm]
  have hu (j) : (A j).edgeFinset = univ.filter fun e ↦ e ∈ (A j).edgeSet := by
    ext e
    simp
  simp_rw [he, hu]
  simp only [star, triples, filter_filter, sum_filter, Fintype.sum_prod_type, path_mem]

theorem star_column (A : Fin n → SimpleGraph V) (e : Link V n) :
    (univ.filter fun x ↦ e ∈ star A x).card ≤ 3 := by
  by_cases h : e ∈ triples A
  · have hs : (univ.filter fun x ↦ e ∈ star A x) ⊆ vertices e := by
      intro x hx
      exact (mem_filter.mp (mem_filter.mp hx).2).2
    exact (card_le_card hs).trans_eq (triple_card _ h)
  · simp [star, h]

noncomputable def chosen (A : Fin n → SimpleGraph V) (z : Link V n → Bool)
    (j : Fin n) : SimpleGraph V :=
  fromEdgeSet {e | e ∈ (A j).edgeSet ∧ z (j,e)}

omit [Fintype V] in
theorem chosen_iff {A : Fin n → SimpleGraph V} {z : Link V n → Bool}
    {e : Sym2 V} {j : Fin n} :
    e ∈ (chosen A z j).edgeSet ↔ e ∈ (A j).edgeSet ∧ z (j,e) := by
  rw [chosen, edgeSet_fromEdgeSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (A j).not_isDiag_of_mem_edgeSet h.1⟩⟩

omit [Fintype V] in
theorem chosen_le (A : Fin n → SimpleGraph V) (z : Link V n → Bool)
    (j : Fin n) : chosen A z j ≤ A j := by
  intro x y he
  exact (chosen_iff (e := s(x, y)) |>.mp he).1

theorem star_chosen (A : Fin n → SimpleGraph V) (z : Link V n → Bool) (x : Point V n) :
    deg vertices (triples (chosen A z)) x = ((star A x).filter fun e ↦ z e).card := by
  apply congrArg Finset.card
  ext e
  simp only [star, mem_filter, mem_triples, chosen_iff]
  tauto

end LinearArboricity.Cycles.Nibble
