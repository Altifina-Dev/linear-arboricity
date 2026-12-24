import LinearArboricity.Inputs
import Mathlib.Tactic.FieldSimp

/-! A finite symmetric local lemma with a numerical sufficient condition.
We use this in place of a separate independent transversal theorem in §2.4. -/

open Finset
open scoped Classical

namespace LinearArboricity.LocalLemma

variable {ι J : Type*} [Fintype ι] [Fintype J] {A : J → Type*} [∀ j, Fintype (A j)]

omit [Fintype ι] in
theorem prod_complement_lower (s : Finset ι) (x : ℝ) (hx' : x ≤ 1) :
    1 - s.card * x ≤ ∏ _i ∈ s, (1 - x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hx'))
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sq_nonneg x)]

/-- Events may depend on different input sets. Only overlap of those sets
is relevant for independence. -/
theorem avoid (p : ∀ j, A j → ℝ) (hw : ∀ j a, 0 ≤ p j a) (ht : ∀ j, ∑ a, p j a = 1)
    (bad : ι → (∀ j, A j) → Prop) (read : ι → Finset J)
    (hread : ∀ i x y, (∀ j ∈ read i, x j = y j) → (bad i x ↔ bad i y))
    (N : ι → Finset ι) (hN : ∀ i k, i ≠ k → i ∉ N k → Disjoint (read i) (read k))
    (b : ℝ) (hb : 0 ≤ b) (hb' : b < 1)
    (hdeg : ∀ i, (N i).card * b ≤ 1 / 2)
    (hp : ∀ i, mean (weight p) (fun x => if bad i x then 1 else 0) ≤ b / 2) :
    ∃ x, ∀ i, ¬ bad i x := by
  let X (i : ι) (x : ∀ j, A j) : ℝ := if bad i x then 1 else 0
  have he (i) : mean (weight p) (X i) ≤ b * ∏ _j ∈ N i, (1 - b) := by
    have hm := prod_complement_lower (N i) b hb'.le
    have hn : (1 / 2 : ℝ) ≤ ∏ _j ∈ N i, (1 - b) := by linarith only [hm, hdeg i]
    exact (hp i).trans (by rw [div_eq_mul_one_div b]; exact mul_le_mul_of_nonneg_left hn hb)
  have hx : ∀ i x, 0 ≤ X i x := by
    intro i x
    unfold X
    split <;> simp
  have hr : ∀ i x y, (∀ j ∈ read i, x j = y j) → X i x = X i y := by
    intro i x y h
    simp only [X, hread i x y h]
  obtain ⟨x, _, hs⟩ := independent_inputs id p hw ht X hx read hr N
    (fun _ _ h e => (h e).elim) hN (fun _ => b) (fun _ => ⟨hb, hb'⟩) he
  refine ⟨x, fun i h => ?_⟩
  have hi := hs i
  simp [X, h] at hi

variable {m : ℕ}

noncomputable def uniform (J : Type*) (m : ℕ) : J → Fin m → ℝ := fun _ _ => 1 / m

omit [Fintype J] in
theorem uniform_sum (hm : 0 < m) (j : J) : ∑ a, uniform J m j a = 1 := by
  have hn : (m : ℝ) ≠ 0 := by positivity
  simp [uniform, hn]

theorem pair_probability (hm : 0 < m) {i j : J} (hij : i ≠ j) (a b : Fin m) :
    mean (weight (uniform J m)) (fun x => if x i = a ∧ x j = b then 1 else 0) =
      1 / (m : ℝ)^2 := by
  let p (k : J) (c : Fin m) : ℝ :=
    if (k = i → c = a) ∧ (k = j → c = b) then 1 / m else 0
  have hz (x : J → Fin m) : weight (uniform J m) x * (if x i = a ∧ x j = b then 1 else 0) =
      ∏ k, p k (x k) := by
    by_cases ha : x i = a
    · by_cases hb : x j = b
      · rw [if_pos ⟨ha, hb⟩, mul_one]
        exact prod_congr rfl fun k _ => (if_pos (show (k = i → x k = a) ∧ (k = j → x k = b)
          from ⟨fun h => h.symm ▸ ha, fun h => h.symm ▸ hb⟩)).symm
      · rw [if_neg (fun h => hb h.2), mul_zero]
        exact (prod_eq_zero (mem_univ j) (by simp [p, hb])).symm
    · rw [if_neg (fun h => ha h.1), mul_zero]
      exact (prod_eq_zero (mem_univ i) (by simp [p, ha])).symm
  unfold mean
  simp_rw [hz]
  rw [← Fintype.prod_sum p]
  let s (k : J) := ∑ c, p k c
  have si : s i = 1 / m := by simp [s, p, hij]
  have sj : s j = 1 / m := by simp [s, p, hij.symm]
  have sr : ∏ k ∈ (univ.erase i).erase j, s k = 1 := by
    refine prod_eq_one fun k hk => ?_
    have hi := (mem_erase.mp (mem_erase.mp hk).2).1
    have hj := (mem_erase.mp hk).1
    simpa [p, s, hi, hj, uniform] using uniform_sum hm k
  change (∏ k, s k) = _
  rw [← mul_prod_erase _ s (mem_univ i), ← mul_prod_erase _ s
    (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), si, sj, sr, mul_one, ← sq, div_pow, one_pow]

end LinearArboricity.LocalLemma
