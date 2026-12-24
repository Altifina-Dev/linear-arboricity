import LinearArboricity.Avoid

/-! Independent representatives for §2.4, Step 3. Here the number of choices
per block can be taken arbitrarily large relative to the conflict degree.
The local lemma therefore suffices with the factor 16 below. -/

open Finset
open scoped Classical

namespace LinearArboricity.Transversal

open LocalLemma

variable {J E : Type*} [Fintype J] [Fintype E] {m r : ℕ}

theorem avoid_pairs (hm : 2 ≤ m) (hr : 16 * r ≤ m)
    (u v : E → J) (a b : E → Fin m)
    (hne : ∀ e, u e ≠ v e)
    (hc : ∀ i, (univ.filter fun e => u e = i ∨ v e = i).card ≤ 2 * m * r) :
    ∃ x : J → Fin m, ∀ e, ¬ (x (u e) = a e ∧ x (v e) = b e) := by
  let read (e : E) : Finset J := {u e, v e}
  let touch (j : J) := univ.filter fun e => u e = j ∨ v e = j
  let N (e : E) := touch (u e) ∪ touch (v e)
  let bad (e : E) (x : J → Fin m) := x (u e) = a e ∧ x (v e) = b e
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < m := by linarith
  have h₀ : 0 < m := by omega
  apply avoid (uniform J m) (fun _ _ => by unfold uniform; positivity)
    (uniform_sum h₀) bad read _ N _ (2 / (m : ℝ)^2) (by positivity)
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · intro e
    have hh := (card_union_le (touch (u e)) (touch (v e))).trans
      (add_le_add (hc (u e)) (hc (v e)))
    have hh' : ((N e).card : ℝ) ≤ 2 * m * r + 2 * m * r := by exact_mod_cast hh
    have hr' : 16 * (r : ℝ) ≤ m := by exact_mod_cast hr
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hh', mul_le_mul_of_nonneg_right hr' hpos.le]
  · intro e
    unfold bad
    refine le_of_eq (Eq.trans ?_ ((pair_probability h₀ (hne e) (a e) (b e)).trans (by ring)))
    apply congrArg (mean (weight (uniform J m)))
    funext x
    split <;> simp_all only
  · intro e x y h
    unfold bad
    rw [h _ (show u e ∈ read e by simp [read]), h _ (show v e ∈ read e by simp [read])]
  · intro e e' _ h
    apply disjoint_left.mpr
    intro j hj hj'
    simp only [read, mem_insert, mem_singleton] at hj hj'
    apply h
    simp only [N, touch, mem_union, mem_filter, mem_univ, true_and]
    rcases hj with rfl | rfl <;> rcases hj' with he | he <;> tauto

variable (R : J × Fin m → J × Fin m → Prop)

/-- Bad pairs between distinct blocks. Counting both orientations simplifies
the degree calculation. -/
abbrev Edge := {e : (J × Fin m) × (J × Fin m) // e.1.1 ≠ e.2.1 ∧ R e.1 e.2}



theorem first_bound
    (hc : ∀ z : J × Fin m, (univ.filter fun y : J × Fin m => z.1 ≠ y.1 ∧ R z y).card ≤ r) (i : J) :
    (univ.filter fun e : Edge R => e.val.1.1 = i).card ≤ m * r := by
  let row (a : Fin m) := univ.filter fun e : Edge R => e.val.1 = (i, a)
  have bound (a : Fin m) : (row a).card ≤ r := by
    refine le_trans ?_ (hc (i, a))
    refine card_le_card_of_injOn (fun e => e.val.2) ?_ ?_
    · intro e he
      have hh := (mem_filter.mp he).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← hh]
      exact e.property
    · intro e he e' he' heq
      exact Subtype.ext (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) heq)
  have hsub : (univ.filter fun e : Edge R => e.val.1.1 = i) ⊆ univ.biUnion row := by
    intro e he
    exact mem_biUnion.mpr ⟨e.val.1.2, mem_univ _, mem_filter.mpr
      ⟨mem_univ _, Prod.ext (mem_filter.mp he).2 rfl⟩⟩
  exact (card_le_card hsub).trans ((card_biUnion_le).trans
    ((sum_le_sum (s := univ) (fun a _ => bound a)).trans (by simp)))

theorem independent (hm : 2 ≤ m) (hr : 16 * r ≤ m) (hs : Symmetric R)
    (hc : ∀ z : J × Fin m, (univ.filter fun y : J × Fin m => z.1 ≠ y.1 ∧ R z y).card ≤ r) :
    ∃ x : J → Fin m, ∀ i j, i ≠ j → ¬ R (i, x i) (j, x j) := by
  let swap (e : Edge R) : Edge R := ⟨(e.val.2, e.val.1), e.property.1.symm, hs e.property.2⟩
  have bound (i : J) :
      (univ.filter fun e : Edge R => e.val.1.1 = i ∨ e.val.2.1 = i).card ≤ 2 * m * r := by
    let A := univ.filter fun e : Edge R => e.val.1.1 = i
    let B := univ.filter fun e : Edge R => e.val.2.1 = i
    have h : B.card ≤ A.card := by
      refine card_le_card_of_injOn swap (fun e he => mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp he).2⟩) ?_
      exact fun _ _ _ _ e => congrArg swap e
    rw [filter_or]
    have ha := first_bound R hc i
    exact (card_union_le A B).trans ((add_le_add ha (h.trans ha)).trans (by rw [two_mul, add_mul]))
  obtain ⟨x, hx⟩ := avoid_pairs (E := Edge R) hm hr
    (fun e => e.val.1.1) (fun e => e.val.2.1) (fun e => e.val.1.2) (fun e => e.val.2.2)
    (fun e => e.property.1) bound
  exact ⟨x, fun i j ne h => hx ⟨((i, x i), (j, x j)), ne, h⟩ ⟨rfl, rfl⟩⟩

end LinearArboricity.Transversal
