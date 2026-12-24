import LinearArboricity.ChoiceRound

/-!
# Equalizing the number of trials in a matching round

Unused slots have empty support. All coordinates can therefore be indexed
by one fixed finite type, including vertices with no remaining edges.
-/

open scoped Classical
open Finset

namespace LinearArboricity.Cycles.Nibble

universe u

variable {W J I Z : Type u} [Fintype W] [Fintype J] [Fintype I] [Fintype Z]
    {E : J → Finset W} {A : Finset J} {C : I → Finset W} {m : I → ℝ}
    {h d : ℝ} {k : ℕ}

noncomputable def trialsAt (F : Z → Finset W) (x : W) : Finset Z :=
  univ.filter fun z ↦ x ∈ F z

omit [Fintype W] in
theorem mem_trialsAt {F : Z → Finset W} {x : W} {z : Z} :
    z ∈ trialsAt F x ↔ x ∈ F z := by simp [trialsAt]

structure Trials (E : J → Finset W) (A : Finset J) (k : ℕ) (F : Z → Finset W)
    (link : J ↪ Z) : Prop where
  same : ∀ j ∈ A, F (link j) = E j
  size : ∀ z, (F z).card ≤ 3
  regular : ∀ x, (trialsAt F x).card = k
  pair : ∀ x y, x ≠ y → (trialsAt F x ∩ trialsAt F y).card ≤ 2

abbrev Slots (W J : Type u) (k : ℕ) := J ⊕ W × Fin k

noncomputable def trial (E : J → Finset W) (A : Finset J) (k : ℕ) :
    Slots W J k → Finset W
  | .inl j => if j ∈ A then E j else ∅
  | .inr p => if p.2.val < k - deg E A p.1 then {p.1} else ∅

private theorem slot_count (m k : ℕ) (hm : m ≤ k) :
    (∑ i : Fin k, if i.val < m then 1 else 0 : ℕ) = m := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  refine Eq.trans ?_ (Fintype.card_fin m)
  rw [← card_univ]
  refine card_bij (fun i hi ↦ (⟨i.val, (mem_filter.mp hi).2⟩ : Fin m)) ?_ ?_ ?_
  · exact fun _ _ ↦ mem_univ _
  · intro i _ j _ he
    exact Fin.ext (congrArg (fun z : Fin m ↦ z.val) he)
  · intro i _
    exact ⟨i.castLE hm, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩

private theorem trial_reg (x : W) (hu : deg E A x ≤ k) :
    (trialsAt (trial E A k) x).card = k := by
  have he : (∑ j, if x ∈ trial E A k (.inl j) then 1 else 0 : ℕ) = deg E A x := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, deg]
    apply congrArg Finset.card
    ext j
    by_cases hj : j ∈ A <;> simp [trial, hj]
  have hs : (∑ p : W × Fin k, if x ∈ trial E A k (.inr p) then 1 else 0 : ℕ) =
      k - deg E A x := by
    rw [Fintype.sum_prod_type, sum_eq_single x]
    · refine Eq.trans ?_ (slot_count _ _ (Nat.sub_le _ _))
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases h : i.val < k - deg E A x <;> simp [trial, h]
    · intro y _ hy
      refine sum_eq_zero fun i _ ↦ ?_
      by_cases h : i.val < k - deg E A y <;> simp [trial, h, Ne.symm hy]
    · simp
  rw [trialsAt, card_eq_sum_ones, sum_filter, Fintype.sum_sum_type, he, hs]
  omega

theorem Setup.trials (a : Setup E A C m h d) (hu : ∀ x, deg E A x ≤ k) :
    Trials E A k (trial E A k) ⟨Sum.inl, Sum.inl_injective⟩ := by
  refine ⟨fun j hj ↦ by simp [trial, hj], ?_, fun x ↦ trial_reg _ (hu x), ?_⟩
  · intro z
    cases z with
    | inl j =>
      by_cases hj : j ∈ A
      · simp [trial, hj, a.triple j hj]
      · simp [trial, hj]
    | inr p => simp [trial]; split <;> simp
  · intro x y hxy
    letI : DecidableEq (Slots W J k) := fun _ _ ↦ Classical.propDecidable _
    have hs : trialsAt (trial E A k) x ∩ trialsAt (trial E A k) y =
        (A.filter fun j ↦ x ∈ E j ∧ y ∈ E j).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext z
      cases z with
      | inl j => by_cases hj : j ∈ A <;> simp [mem_trialsAt, trial, hj]
      | inr p =>
        by_cases hp : p.2.val < k - deg E A p.1
        · simp [mem_trialsAt, trial, hp]
          grind
        · simp [mem_trialsAt, trial, hp]
    rw [hs, card_map]
    exact a.pair _ _ hxy

end LinearArboricity.Cycles.Nibble
