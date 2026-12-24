import LinearArboricity.ChoiceTriple

/-! Recovering the partial list choice from the matching of triples. -/

open scoped Classical
open Finset SimpleGraph

namespace LinearArboricity.Cycles.Nibble

attribute [local instance 2500] pointDec

universe u

variable {V : Type u} {n : ℕ} {M : SimpleGraph V} {A T : Fin n → SimpleGraph V}
    {P : Finset (Link V n)} {r : V → ℕ}

noncomputable def missed (P : Finset (Link V n)) : Finset (Fin n) :=
  univ.filter fun j ↦ Sum.inl j ∉ P.biUnion vertices

theorem missed_card (P : Finset (Link V n)) (C : Finset (Fin n)) :
    (missed P ∩ C).card = (labels V C \ P.biUnion vertices).card := by
  rw [← labels_card (V := V)]
  apply congrArg Finset.card
  ext x
  cases x <;> simp [missed, and_comm]

theorem covered_iff {j : Fin n} :
    j ∉ missed P ↔ ∃ e, (j, e) ∈ P := by
  have he : j ∉ missed P ↔ Sum.inl j ∈ P.biUnion vertices := by
    simp only [missed, mem_filter, mem_univ, true_and, not_not]
  rw [he]
  constructor
  · intro h
    obtain ⟨⟨k, e⟩, hk, hj⟩ := mem_biUnion.mp h
    exact ⟨e, (label_mem.mp hj).symm ▸ hk⟩
  · rintro ⟨e, he⟩
    exact mem_biUnion.mpr ⟨(j, e), he, label_mem.mpr rfl⟩

private theorem Matched.unique (p : Matched vertices P) {e f : Link V n}
    (he : e ∈ P) (hf : f ∈ P) {x : Point V n} (hx : x ∈ vertices e) (hy : x ∈ vertices f) :
    e = f :=
  by_contra fun h ↦ disjoint_left.mp (p e he f hf h) hx hy

variable [Fintype V]

attribute [local instance 2500] heightDec

theorem Matched.pack (p : Matched vertices P) (hs : P ⊆ triples T)
    (ht : ∀ j, T j ≤ A j) (hr : Ranked M T r)
    (hm : ∀ x, M.degree x ≤ 1) (sep : Pairwise fun i j ↦ Disjoint (A i).edgeSet (A j).edgeSet) :
    ∃ B, Packing M A (missed P) B := by
  let B : SimpleGraph V := fromEdgeSet (Prod.snd '' (P : Set (Link V n)))
  have he (e : Sym2 V) : e ∈ B.edgeSet ↔ ∃ j, (j, e) ∈ P := by
    unfold B
    rw [edgeSet_fromEdgeSet]
    constructor
    · rintro ⟨⟨⟨j, f⟩, hj, h⟩, _⟩
      change f = e at h
      exact ⟨j, h ▸ hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨⟨(j, e), hj, rfl⟩, (T j).not_isDiag_of_mem_edgeSet (mem_triples.mp (hs hj))⟩
  have hl (j) (e) (hj : (j, e) ∈ P) : e ∈ (A j).edgeSet :=
    edgeSet_mono (ht j) (mem_triples.mp (hs hj))
  refine ⟨B, ?_, ?_, hr.linear hm ?_ ?_⟩
  · intro e hb
    obtain ⟨j, hj⟩ := (he e).mp hb
    exact ⟨j, covered_iff.mpr ⟨e, hj⟩, hl j e hj⟩
  · intro j hj
    obtain ⟨e, he'⟩ := covered_iff.mp hj
    refine ⟨e, ⟨hl j e he', (he e).mpr ⟨j, he'⟩⟩, ?_⟩
    rintro f ⟨hf, hf'⟩
    obtain ⟨i, hi⟩ := (he f).mp hf'
    obtain rfl : i = j := by_contra fun hn ↦ Set.disjoint_left.mp (sep hn) (hl i f hi) hf
    exact congrArg Prod.snd (p.unique hi he' (label_mem.mpr rfl) (label_mem.mpr rfl))
  · intro x
    rw [← card_neighborFinset_eq_degree]
    apply card_le_one_iff.mpr
    intro y z hy hz
    obtain ⟨i, hi⟩ := (he s(x, y)).mp ((B.mem_neighborFinset _ _).mp hy)
    obtain ⟨j, hj⟩ := (he s(x, z)).mp ((B.mem_neighborFinset _ _).mp hz)
    have h : s(x, y) = s(x, z) := congrArg Prod.snd (p.unique hi hj
      (path_mem.mpr (Sym2.mem_mk_left _ _)) (path_mem.mpr (Sym2.mem_mk_left _ _)))
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1
  · intro x y h
    obtain ⟨j, hj⟩ := (he s(x, y)).mp h
    exact ⟨j, mem_triples.mp (hs hj)⟩

end LinearArboricity.Cycles.Nibble
