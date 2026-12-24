import LinearArboricity.ChoiceVicinity
import LinearArboricity.ChoiceLossRate
import LinearArboricity.ChoiceAtoms

/-! Conditional degree estimates in a matching round. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cycles.Nibble

open Sampling LocalLemma

universe u

variable {W J Z : Type u} [Fintype Z] {E : J → Finset W} {A : Finset J}
    {k : ℕ} {F : Z → Finset W} {link : J ↪ Z} {h d ε : ℝ} {x : W}

noncomputable def weights (Z : Type u) [Fintype Z] (h : ℝ) (k : ℕ) :=
  weight (fun _ : Z ↦ coin (mark h k))

theorem Trials.pair_count (t : Trials E A k F link) (X : Finset W) (hx : X.card = 2) :
    (region F X).card ≤ 2*k ∧ 2*k ≤ (region F X).card + 2 := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hx
  have he : region F {x, y} = trialsAt F x ∪ trialsAt F y := by
    ext i
    simp [mem_region, mem_trialsAt]
  rw [he]
  have hc := card_union_add_card_inter (trialsAt F x) (trialsAt F y)
  rw [t.regular x, t.regular y] at hc
  have hu := t.pair x y hxy
  omega

theorem Trials.preserve_bounds (t : Trials E A k F link) (a : Rates h d ε k)
    {j : J} (hj : (E j).card = 3) (hx : x ∈ E j) :
    decay h ≤ prob (mark h k) (fun z ↦ Preserve E F x z j) ∧
      prob (mark h k) (fun z ↦ Preserve E F x z j) ≤ decay h + 2 * rate h k := by
  have hc := t.pair_count ((E j).erase x) (by rw [card_erase_of_mem hx, hj])
  unfold Preserve
  rw [none_marked]
  exact a.remaining hc.1 hc.2

theorem Trials.expectation (t : Trials E A k F link) (a : Rates h d ε k)
    (ht : ∀ j ∈ A, (E j).card = 3) (x : W) :
    decay h * deg E A x ≤ mean (weights Z h k) (estimate E F A x) ∧
      mean (weights Z h k) (estimate E F A x) ≤ decay h * deg E A x + 2 * rate h k * k := by
  let S := A.filter fun j ↦ x ∈ E j
  have hb (j) (hj : j ∈ S) :=
    t.preserve_bounds a (ht j (mem_filter.mp hj).1) (mem_filter.mp hj).2
  unfold weights estimate
  rw [prob_tests]
  constructor
  · have hl := sum_le_sum (s := S) fun j hj ↦ (hb j hj).1
    rw [sum_const, nsmul_eq_mul, mul_comm] at hl
    exact hl
  · have hu := sum_le_sum (s := S) fun j hj ↦ (hb j hj).2
    rw [sum_const, nsmul_eq_mul, mul_comm, add_mul] at hu
    exact hu.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (t.degree_bound x)) (mul_nonneg (by norm_num) a.rate_pos.le)))

theorem Trials.degree_close [Fintype W] (t : Trials E A k F link) (a : Rates h d ε k)
    (ht : ∀ j ∈ A, (E j).card = 3) {z : Z → Bool} (hx : Alive F z x)
    (hz : |estimate E F A x z - mean (weights Z h k) (estimate E F A x)| ≤ d / (2 * h^6)) :
    |(deg E (rest E A (deleted F z)) x : ℝ) - decay h * deg E A x| ≤
      (1 / h^6) * (d * decay h) := by
  rw [rest_degree E A hx]
  change |estimate E F A x z - _| ≤ _
  obtain ⟨hl, hu⟩ := t.expectation a ht x
  have he : 0 ≤ 2 * rate h k * k :=
    mul_nonneg (mul_nonneg (by norm_num) a.rate_pos.le) (Nat.cast_nonneg _)
  rw [abs_le]
  exact ⟨by linarith only [a.room, hl, he, (abs_le.mp hz).1],
    by linarith only [a.room, hu, (abs_le.mp hz).2]⟩

end LinearArboricity.Cycles.Nibble
