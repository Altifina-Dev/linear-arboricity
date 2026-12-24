import LinearArboricity.ChoiceTrials

/-! Isolated marked triples and the surviving vertices of a round. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cycles.Nibble

universe u

variable {W J Z : Type u} [Fintype Z] {E : J → Finset W} {A : Finset J}
    {k : ℕ} {F : Z → Finset W} {link : J ↪ Z} {x : W}

noncomputable def region (F : Z → Finset W) (X : Finset W) :=
  X.biUnion (trialsAt F)

theorem mem_region {X : Finset W} {i : Z} :
    i ∈ region F X ↔ ∃ x ∈ X, x ∈ F i := by simp [region, mem_trialsAt]

def Alive (F : Z → Finset W) (z : Z → Bool) (x : W) :=
  ∀ i ∈ trialsAt F x, z i = false

def Isolated (E : J → Finset W) (F : Z → Finset W) (link : J ↪ Z) (z : Z → Bool)
    (j : J) : Prop :=
  z (link j) = true ∧ ∀ i ∈ region F (E j), i ≠ link j → z i = false

noncomputable def select (E : J → Finset W) (F : Z → Finset W) (link : J ↪ Z)
    (A : Finset J) (z : Z → Bool) := A.filter (Isolated E F link z)

noncomputable def deleted [Fintype W] (F : Z → Finset W) (z : Z → Bool) :=
  univ.filter fun x ↦ ¬Alive F z x

def Covered (E : J → Finset W) (F : Z → Finset W) (link : J ↪ Z) (A : Finset J)
    (z : Z → Bool) (x : W) : Prop :=
  ∃ j ∈ A, x ∈ E j ∧ Isolated E F link z j

def Lost (E : J → Finset W) (F : Z → Finset W) (link : J ↪ Z) (A : Finset J)
    (z : Z → Bool) (x : W) : Prop :=
  ¬Alive F z x ∧ ¬Covered E F link A z x

def Preserve (E : J → Finset W) (F : Z → Finset W) (x : W) (z : Z → Bool)
    (j : J) : Prop :=
  ∀ i ∈ region F ((E j).erase x), z i = false

variable {z : Z → Bool}

theorem mem_select {j : J} :
    j ∈ select E F link A z ↔ j ∈ A ∧ Isolated E F link z j := mem_filter

theorem mem_deleted [Fintype W] : x ∈ deleted F z ↔ ¬Alive F z x := by simp [deleted]

theorem covered_iff_mem : Covered E F link A z x ↔ x ∈ (select E F link A z).biUnion E := by
  simp only [Covered, mem_biUnion, mem_select]
  grind

theorem Trials.selected (a : Trials E A k F link) (z : Z → Bool) :
    Matched E (select E F link A z) := by
  intro i hi j hj hij
  obtain ⟨_, hi⟩ := mem_select.mp hi
  obtain ⟨hj, hz⟩ := mem_select.mp hj
  refine disjoint_left.mpr fun x hx hy ↦ ?_
  have h := hi.2 (link j) (mem_region.mpr ⟨x, hx, by rw [a.same _ hj]; exact hy⟩)
    (link.injective.ne hij.symm)
  exact Bool.noConfusion (h.symm.trans hz.1)

theorem Trials.covered_dead (a : Trials E A k F link) (hc : Covered E F link A z x) :
    ¬Alive F z x := by
  obtain ⟨j, hj, hx, hz⟩ := hc
  intro h
  have he := h (link j) (mem_trialsAt.mpr (by rw [a.same _ hj]; exact hx))
  exact Bool.noConfusion (he.symm.trans hz.1)

theorem Trials.selected_subset [Fintype W] (a : Trials E A k F link) (z : Z → Bool) :
    (select E F link A z).biUnion E ⊆ deleted F z :=
  fun _ h ↦ mem_deleted.mpr (a.covered_dead (covered_iff_mem.mpr h))

theorem preserve_iff {j : J} :
    Preserve E F x z j ↔ ∀ y ∈ E j, y ≠ x → Alive F z y := by
  constructor
  · intro h y hy hn i hi
    exact h i (mem_region.mpr ⟨y, mem_erase.mpr ⟨hn, hy⟩, mem_trialsAt.mp hi⟩)
  · intro h i hi
    obtain ⟨y, hy, hx⟩ := mem_region.mp hi
    exact h y (mem_erase.mp hy).2 (mem_erase.mp hy).1 i (mem_trialsAt.mpr hx)

theorem rest_degree [Fintype W] (E : J → Finset W) (A : Finset J) (hx : Alive F z x) :
    deg E (rest E A (deleted F z)) x = ((A.filter fun j ↦ x ∈ E j).filter (Preserve E F x z)).card := by
  unfold deg
  apply congrArg Finset.card
  ext j
  simp only [rest, mem_filter, disjoint_left, mem_deleted, not_not, preserve_iff]
  grind

theorem Trials.region_bound (a : Trials E A k F link) (X : Finset W) :
    (region F X).card ≤ X.card * k := by
  refine card_biUnion_le.trans ?_
  simp only [a.regular, sum_const, smul_eq_mul]
  exact le_rfl

theorem Trials.degree_bound (a : Trials E A k F link) (x : W) :
    deg E A x ≤ k := by
  have hs : ((A.filter fun j ↦ x ∈ E j).map link) ⊆ trialsAt F x := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    rw [mem_trialsAt, a.same j (mem_filter.mp hj).1]
    exact (mem_filter.mp hj).2
  rw [deg, ← card_map link]
  exact (card_le_card hs).trans_eq (a.regular x)

end LinearArboricity.Cycles.Nibble
