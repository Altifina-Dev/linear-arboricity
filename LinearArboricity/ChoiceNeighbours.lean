import LinearArboricity.ChoiceControl
import LinearArboricity.ChoiceRates

/-! Row and column counts for the local lemma in a matching round. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cycles.Nibble

universe u

variable {W J Z I : Type u} [Fintype W] [Fintype Z] [Fintype I] {E : J → Finset W} {A : Finset J}
    {k : ℕ} {F : Z → Finset W} {link : J ↪ Z} {h d ε : ℝ} {C : I → Finset W} {m : I → ℝ}

abbrev Test (W I : Type u) := W ⊕ I × Bool

noncomputable def reads (F : Z → Finset W) (C : I → Finset W) (t : Test W I) :=
  match t with
  | .inl x => vicinity F x
  | .inr p => localSet F (C p.1)

private theorem cube (a : Rates h d ε k) :
    100 * exp h * exp h * exp h ≤ exp (10*h) := by
  have he : 100 ≤ exp (7*h) := by linarith only [a.large, Real.add_one_le_exp (7*h)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (exp_pos _).le) (exp_pos _).le) (exp_pos _).le) ?_
  rw [← exp_add, ← exp_add, ← exp_add, show 7*h + h + h + h = 10*h by ring]

omit [Fintype W] in
theorem Trials.near_set (t : Trials E A k F link) (S : Finset W) :
    (localSet F S).card ≤ S.card * (3 * k^2) := by
  refine card_biUnion_le.trans ((sum_le_sum fun x _ ↦ t.near x).trans ?_)
  rw [sum_const, smul_eq_mul]

omit [Fintype W] in
theorem Trials.read_size (t : Trials E A k F link) (s : Setup E A C m h d)
    (a : Rates h d ε k) (i : Test W I) :
    ((reads F C i).card : ℝ) ≤ exp (10*h) := by
  have he : 1 ≤ exp h := Real.one_le_exp_iff.mpr a.hpos.le
  have hk := a.kd.trans (mul_le_mul_of_nonneg_left a.upper (by norm_num))
  have hk' := pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2
  have hl : 3 * (k : ℝ)^2 ≤ 100 * exp h * exp h := by linarith only [hk', sq_nonneg (exp h)]
  refine le_trans ?_ (cube a)
  cases i with
  | inl x =>
    have h : ((vicinity F x).card : ℝ) ≤ 3 * (k : ℝ)^2 := by exact_mod_cast t.near x
    exact h.trans (hl.trans (le_mul_of_one_le_right (by positivity) he))
  | inr p =>
    have h : ((localSet F (C p.1)).card : ℝ) ≤ (C p.1).card * (3 * (k : ℝ)^2) := by
      exact_mod_cast t.near_set (C p.1)
    rw [mul_comm _ (exp _)]
    exact h.trans (mul_le_mul (s.size _) hl (by positivity) (exp_pos _).le)

theorem Trials.read_overlap (t : Trials E A k F link) (s : Setup E A C m h d)
    (a : Rates h d ε k) (i : Z) :
    ((univ.filter fun q ↦ i ∈ reads F C q).card : ℝ) ≤ exp (10*h) := by
  let X := univ.filter fun x ↦ i ∈ vicinity F x
  let Y := univ.filter fun j ↦ i ∈ localSet F (C j)
  let col x := univ.filter fun j ↦ x ∈ C j
  have hy : Y ⊆ X.biUnion col := by
    intro j hj
    obtain ⟨x, hx, hi⟩ := mem_biUnion.mp (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hi⟩, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have hy' : (Y.card : ℝ) ≤ X.card * exp h := by
    calc
      _ ≤ ((∑ x ∈ X, (col x).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr ((card_le_card hy).trans card_biUnion_le)
      _ ≤ ∑ _x ∈ X, exp h := by rw [Nat.cast_sum]; exact sum_le_sum fun x _ ↦ s.occurs x
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hx : (X.card : ℝ) ≤ 9 * k := by exact_mod_cast t.near_column i
  have hc : (univ.filter fun q ↦ i ∈ reads F C q).card = X.card + 2 * Y.card := by
    simp only [X, Y, card_eq_sum_ones, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, reads]
    simp only [Fintype.sum_bool, two_mul, sum_add_distrib]
  have he : 1 ≤ exp h := Real.one_le_exp_iff.mpr a.hpos.le
  have hk := a.kd.trans (mul_le_mul_of_nonneg_left a.upper (by norm_num))
  have hu : (X.card : ℝ) ≤ 18 * exp h := by linarith only [hx, hk]
  rw [hc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  refine le_trans ?_ (cube a)
  linarith only [hy', mul_le_mul_of_nonneg_right hu (exp_pos h).le,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) X.card),
    mul_le_mul_of_nonneg_left he (sq_nonneg (exp h)), sq_nonneg (exp h)]

end LinearArboricity.Cycles.Nibble
