import LinearArboricity.ChoiceRank

/-!
# Iterating the matching round in §6.2

An edge j has end set E j containing two path ends and a label. The
iteration only needs the outcome of one round. The set D includes every
deleted vertex, even one whose trial did not produce a matching edge.
-/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cycles.Nibble

universe u

variable {W J I : Type u} {E : J → Finset W} {A B P Q : Finset J} {D : Finset W}
    {C : I → Finset W} {m : I → ℝ} {h d ε : ℝ}

def Matched (E : J → Finset W) (P : Finset J) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (E i) (E j)

noncomputable def deg (E : J → Finset W) (A : Finset J) (x : W) : ℕ :=
  (A.filter fun j ↦ x ∈ E j).card

noncomputable def rest (E : J → Finset W) (A : Finset J) (D : Finset W) : Finset J :=
  A.filter fun j ↦ Disjoint (E j) D

structure Bounds (E : J → Finset W) (A : Finset J) (C : I → Finset W)
    (d ε : ℝ) : Prop where
  upper : ∀ x, (deg E A x : ℝ) ≤ (1 + ε) * d
  lower : ∀ i, ∀ x ∈ C i, (1 - ε) * d ≤ (deg E A x : ℝ)

structure Setup [Fintype I] (E : J → Finset W) (A : Finset J)
    (C : I → Finset W) (m : I → ℝ) (h d : ℝ) : Prop where
  triple : ∀ j ∈ A, (E j).card = 3
  pair : ∀ x y, x ≠ y → (A.filter fun j ↦ x ∈ E j ∧ y ∈ E j).card ≤ 2
  occurs : ∀ x, ((univ.filter fun i ↦ x ∈ C i).card : ℝ) ≤ exp h
  size : ∀ i, ((C i).card : ℝ) ≤ exp h
  scale : ∀ i, ((C i).card : ℝ) ≤ 10 * m i
  large : ∀ i, (C i).Nonempty → h^10 * d ≤ m i

structure Round (E : J → Finset W) (A : Finset J) (C : I → Finset W) (m : I → ℝ)
    (h d ε : ℝ) (P : Finset J) (D : Finset W) : Prop where
  subset : P ⊆ A
  matching : Matched E P
  removed : P.biUnion E ⊆ D
  degree : Bounds E (rest E A D) (fun i ↦ C i \ D)
    (d * exp (-2 / h^2)) (ε + 1 / h^6)
  survive : ∀ i, ((C i \ D).card : ℝ) ≤ exp (-1 / h^2) * (C i).card + m i / h^4
  lost : ∀ i, (((C i ∩ D) \ P.biUnion E).card : ℝ) ≤ 41 * m i / h^4

/-- Single-round existence claim, prior to the iteration. -/
def OneRound : Prop :=
  ∃ H : ℝ, ∀ h d ε : ℝ, H ≤ h → h^13 ≤ d → d ≤ exp h → 0 ≤ ε → ε ≤ 1 / h^3 →
    ∀ (W J I : Type u) [Fintype W] [Fintype J] [Fintype I]
      (E : J → Finset W) (A : Finset J) (C : I → Finset W) (m : I → ℝ),
      Setup E A C m h d → Bounds E A C d ε → ∃ P D, Round E A C m h d ε P D

theorem Setup.nonneg [Fintype I] (a : Setup E A C m h d) (i : I) : 0 ≤ m i := by
  linarith only [a.scale i, Nat.cast_nonneg (α := ℝ) (C i).card]

theorem Setup.restrict [Fintype I] (a : Setup E A C m h d) (D : Finset W)
    (hd : 0 ≤ d) :
    Setup E (rest E A D) (fun i ↦ C i \ D) m h (d * exp (-2 / h^2)) := by
  have hs : rest E A D ⊆ A := filter_subset _ _
  have hc (i) : C i \ D ⊆ C i := sdiff_subset
  have hb (i) : ((C i \ D).card : ℝ) ≤ (C i).card := Nat.cast_le.mpr (card_le_card (hc i))
  refine ⟨fun j hj ↦ a.triple j (hs hj), fun x y hxy ↦
    (card_le_card (filter_subset_filter _ hs)).trans (a.pair x y hxy), ?_,
    fun i ↦ (hb i).trans (a.size i), fun i ↦ (hb i).trans (a.scale i), ?_⟩
  · intro x
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (a.occurs x)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, hc i (mem_filter.mp hi).2⟩
  · intro i hi
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (a.large i (hi.mono (hc i)))
    exact mul_le_of_le_one_right hd (Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))

theorem Round.join (r : Round E A C m h d ε P D) (hs : Q ⊆ rest E A D)
    (hq : Matched E Q) : P ∪ Q ⊆ A ∧ Matched E (P ∪ Q) := by
  have ho (i) (hi : i ∈ P) (j) (hj : j ∈ Q) : Disjoint (E i) (E j) :=
    ((mem_filter.mp (hs hj)).2.mono_right
      ((subset_biUnion_of_mem E hi).trans r.removed)).symm
  refine ⟨union_subset r.subset (hs.trans (filter_subset _ _)), ?_⟩
  intro i hi j hj hij
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · exact r.matching _ hi _ hj hij
  · exact ho _ hi _ hj
  · exact (ho _ hj _ hi).symm
  · exact hq _ hi _ hj hij

theorem Round.missed (r : Round E A C m h d ε P D) (Q : Finset J) (i : I) :
    ((C i \ (P ∪ Q).biUnion E).card : ℝ) ≤
      (((C i \ D) \ Q.biUnion E).card : ℝ) + 41 * m i / h^4 := by
  have hs : C i \ (P ∪ Q).biUnion E ⊆
      ((C i \ D) \ Q.biUnion E) ∪ ((C i ∩ D) \ P.biUnion E) := by
    intro x hx
    obtain ⟨hc, hn⟩ := mem_sdiff.mp hx
    have hmiss (R : Finset J) (hr : R ⊆ P ∪ Q) : x ∉ R.biUnion E := by
      intro h
      obtain ⟨j, hj, he⟩ := mem_biUnion.mp h
      exact hn (mem_biUnion.mpr ⟨j, hr hj, he⟩)
    by_cases hd : x ∈ D
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hc, hd⟩, hmiss P subset_union_left⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hc, hd⟩, hmiss Q subset_union_right⟩)
  exact le_trans (by exact_mod_cast (card_le_card hs).trans (card_union_le _ _))
    (add_le_add le_rfl (r.lost i))

end LinearArboricity.Cycles.Nibble
