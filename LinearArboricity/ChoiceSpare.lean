import LinearArboricity.Lists
import LinearArboricity.Transversal
import LinearArboricity.Local

/-!
# Choosing spare pairs for the missed lists in §6.1

Give the options in each list equal multiplicity and use a common denominator
for all lists. This changes neither the uniform distribution on each list nor
the load. The symmetric local lemma for independent representatives applies
because each pair can meet at most four ends of paths in the matching.
-/

open scoped Classical
open Finset SimpleGraph

namespace LinearArboricity.Cycles

universe u v
variable {V : Type u} {J : Type v} {M : SimpleGraph V} {T : J → SimpleGraph V}

/-- Two edges cannot both be used if they touch a common matching edge,
including contact at the same end. -/
def Touch (M : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∃ x ∈ e, ∃ y ∈ f, x = y ∨ M.Adj x y

theorem Touch.symm {e f : Sym2 V} (h : Touch M e f) : Touch M f e := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨y, hy, x, hx, hxy.imp Eq.symm (fun h ↦ h.symm)⟩

variable [Fintype V]

private theorem replicated {m : ℕ} (T : SimpleGraph V)
    (hd : T.edgeFinset.card ∣ m) :
    ∃ f : Fin m → Sym2 V, (∀ a, f a ∈ T.edgeSet) ∧
      ∀ x : V, ((univ.filter fun a ↦ x ∈ f a).card : ℝ) ≤
        (m : ℝ) * (T.degree x / (T.edgeFinset.card : ℝ)) := by
  obtain ⟨k, hk⟩ := hd
  let e : Fin m ≃ (↥T.edgeFinset × Fin k) := Fintype.equivOfCardEq (by simpa using hk)
  let f (a : Fin m) := (e a).1.val
  refine ⟨f, fun a ↦ mem_edgeFinset.mp (e a).1.property, fun x ↦ ?_⟩
  let S := univ.filter fun a ↦ x ∈ f a
  have hc : S.card ≤ T.degree x * k := by
    have hu : S.card ≤ (T.incidenceFinset x ×ˢ (univ : Finset (Fin k))).card := by
      refine card_le_card_of_injOn (fun a ↦ (f a, (e a).2)) ?_ ?_
      · intro a ha
        rw [incidenceFinset_eq_filter]
        exact mem_product.mpr ⟨mem_filter.mpr ⟨(e a).1.property, (mem_filter.mp ha).2⟩, mem_univ _⟩
      · intro a _ b _ hab
        have h₁ := congrArg Prod.fst hab
        have h₂ := congrArg Prod.snd hab
        exact e.injective (Prod.ext (Subtype.ext h₁) h₂)
    simpa using hu
  by_cases hz : T.edgeFinset.card = 0
  · have hm : m = 0 := by rw [hk, hz, zero_mul]
    have ht : S.card ≤ m := by simpa using card_le_univ S
    change (S.card : ℝ) ≤ _
    rw [show S.card = 0 by omega, hm]
    simp
  have hp : (T.edgeFinset.card : ℝ) ≠ 0 := by exact_mod_cast hz
  have hc' : (S.card : ℝ) ≤ (T.degree x : ℝ) * k := by exact_mod_cast hc
  refine hc'.trans ?_
  have hm : (m : ℝ) = (T.edgeFinset.card : ℝ) * k := by exact_mod_cast hk
  rw [hm]
  exact le_of_eq (by field_simp)

variable [Fintype J]

private theorem common_denominator (T : J → SimpleGraph V)
    (hpos : ∀ j, 0 < (T j).edgeFinset.card)
    (hload : ∀ x, ∑ j, ((T j).degree x : ℝ) / (T j).edgeFinset.card ≤ 1 / 64) :
    ∃ k : ℕ, 0 < k ∧ ∃ f : J × Fin (64 * k) → Sym2 V,
      (∀ a, f a ∈ (T a.1).edgeSet) ∧ ∀ x : V, (univ.filter fun a ↦ x ∈ f a).card ≤ k := by
  let k := ∏ j, (T j).edgeFinset.card
  let m := 64 * k
  have hk : 0 < k := prod_pos fun j _ ↦ hpos j
  have hd (j : J) : (T j).edgeFinset.card ∣ m :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ j)) _
  choose f hf hb using fun j ↦ replicated (T j) (hd j)
  let F (a : J × Fin m) := f a.1 a.2
  refine ⟨k, hk, F, fun a ↦ hf _ _, fun x ↦ ?_⟩
  have heq : (univ.filter fun a ↦ x ∈ F a).card =
      ∑ j, (univ.filter fun b ↦ x ∈ f j b).card := by
    simp only [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type, F]
  rw [heq]
  have h : (∑ j, ((univ.filter fun b ↦ x ∈ f j b).card : ℝ)) ≤ k := by
    calc
      _ ≤ ∑ j, (m : ℝ) * ((T j).degree x / ((T j).edgeFinset.card : ℝ)) :=
        sum_le_sum fun j _ ↦ hb j x
      _ ≤ m * (1 / 64 : ℝ) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hload x) (Nat.cast_nonneg _)
      _ = k := by simp [m]; ring
  exact_mod_cast h

/-- The expected number of spare choices using an individual end is at
most 1/64. A matching edge has two ends, and each spare choice touches
two matching edges. -/
theorem choose_spares (hm : ∀ x, M.degree x ≤ 1) (T : J → SimpleGraph V)
    (hpos : ∀ j, 0 < (T j).edgeFinset.card)
    (hload : ∀ x, ∑ j, ((T j).degree x : ℝ) / (T j).edgeFinset.card ≤ 1 / 64) :
    ∃ f : J → Sym2 V, (∀ j, f j ∈ (T j).edgeSet) ∧
      ∀ i j, i ≠ j → ¬ Touch M (f i) (f j) := by
  obtain ⟨k, hk, f, hf, hb⟩ := common_denominator T hpos hload
  let R (a b : J × Fin (64 * k)) := Touch M (f a) (f b)
  have hc (a : J × Fin (64 * k)) :
      (univ.filter fun b ↦ a.1 ≠ b.1 ∧ R a b).card ≤ 4 * k := by
    let S := (f a).toFinset.biUnion fun x ↦ insert x (M.neighborFinset x)
    have hs : S.card ≤ 4 := by
      have hsize : (f a).toFinset.card ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide
      calc
        _ ≤ ∑ x ∈ (f a).toFinset, (insert x (M.neighborFinset x)).card := card_biUnion_le
        _ ≤ ∑ _x ∈ (f a).toFinset, 2 := sum_le_sum fun x _ ↦
          (card_insert_le _ _).trans (Nat.add_le_add_right (hm x) _)
        _ ≤ _ := by rw [sum_const, smul_eq_mul]; omega
    let B (y : V) := univ.filter fun b ↦ y ∈ f b
    have hsub : (univ.filter fun b ↦ a.1 ≠ b.1 ∧ R a b) ⊆ S.biUnion B := by
      intro b h
      obtain ⟨x, hx, y, hy, hxy⟩ := (mem_filter.mp h).2.2
      refine mem_biUnion.mpr ⟨y, mem_biUnion.mpr ⟨x, Sym2.mem_toFinset.mpr hx, ?_⟩,
        mem_filter.mpr ⟨mem_univ _, hy⟩⟩
      exact mem_insert.mpr (hxy.imp Eq.symm (M.mem_neighborFinset x y).mpr)
    calc
      _ ≤ (S.biUnion B).card := card_le_card hsub
      _ ≤ ∑ y ∈ S, (B y).card := card_biUnion_le
      _ ≤ ∑ _y ∈ S, k := sum_le_sum fun y _ ↦ hb y
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hs
  obtain ⟨x, hx⟩ := Transversal.independent R (by omega) (by omega : 16 * (4 * k) ≤ 64 * k)
    (fun _ _ h ↦ Touch.symm h) hc
  exact ⟨fun j ↦ f (j, x j), fun j ↦ hf _, hx⟩

end LinearArboricity.Cycles
