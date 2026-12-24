import LinearArboricity.ChoiceDeviation
import LinearArboricity.ChoiceAvoid

/-!
# Simultaneous concentration with sparse dependence

The random coordinates need not be identically distributed. Both the
tolerance and the exponential-moment parameter may depend on the row.
-/

open scoped Classical
open Finset Real

namespace LinearArboricity.Sampling

open LocalLemma

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
    {p : J → A → ℝ} {a : J → A} {q : J → ℝ} {h : ℝ}

theorem concentrate (hw : ∀ j b, 0 ≤ p j b) (hs : ∀ j, ∑ b, p j b = 1)
    (hq : ∀ j, mean (p j) (fun b ↦ if b = a j then 0 else 1) ≤ q j)
    (hh : 100 ≤ h) (f : I → (J → A) → ℝ) (read : I → Finset J) (c t u : I → ℝ)
    (hr : ∀ i, Reads (f i) (read i)) (hc : ∀ i, Changes (f i) (read i) (fun _ ↦ c i))
    (hrow : ∀ i, ((read i).card : ℝ) ≤ exp (10 * h))
    (hcol : ∀ j, ((univ.filter fun i ↦ j ∈ read i).card : ℝ) ≤ exp (10 * h))
    (ht : ∀ i, 0 ≤ t i ∧ t i * c i ≤ 1)
    (hu : ∀ i, h^2 + t i ^ 2 * ((∑ j ∈ read i, q j) * c i ^ 2) ≤ t i * u i) :
    ∃ x, ∀ i, |f i x - mean (weight p) (f i)| ≤ u i := by
  let bad i x := ¬ |f i x - mean (weight p) (f i)| ≤ u i
  have he (i x y) (hy : ∀ j ∈ read i, x j = y j) : bad i x ↔ bad i y := by
    unfold bad
    rw [hr i x y hy]
  have hp (i) : mean (weight p) (fun x ↦ @ite ℝ (bad i x) (Classical.propDecidable _) 1 0) ≤
      2 * exp (-(h^2)) := by
    letI : DecidablePred (bad i) := fun _ ↦ Classical.propDecidable _
    refine difference_tail hw hs hq (hr i) (hc i) (ht i).1
      (fun _ _ ↦ (ht i).2) (u := u i) ?_ (bad i) (fun _ h ↦ le_of_not_ge h)
    rw [← sum_mul]
    exact hu i
  obtain ⟨x, hx⟩ := simultaneous hw hs hh bad read he hrow hcol hp
  exact ⟨x, fun i ↦ not_not.mp (hx i)⟩

omit [Fintype I] [Fintype A] in
theorem mean_bit {q : J → ℝ} (j : J) :
    mean (weight (fun k ↦ coin (q k))) (fun x ↦ if x j then 1 else 0) = q j := by
  rw [mean_coordinate (fun k ↦ coin_sum _) j (fun b ↦ if b then 1 else 0)]
  simp [mean, coin]

omit [Fintype I] [Fintype A] in
theorem count_bits (q : J → ℝ) (S : Finset J) :
    mean (weight (fun k ↦ coin (q k))) (fun x ↦ ((S.filter fun j ↦ x j).card : ℝ)) =
      ∑ j ∈ S, q j := by
  have he (x : J → Bool) : ((S.filter fun j ↦ x j).card : ℝ) =
      ∑ j ∈ S, if x j then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp only [he, mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ mean_bit j

omit [Fintype I] [Fintype J] [Fintype A] in
theorem count_changes (S : Finset J) :
    Changes (fun x : J → Bool ↦ ((S.filter fun j ↦ x j).card : ℝ)) S (fun _ ↦ 1) := by
  intro j hj x y hc
  have he : (S.filter fun k ↦ x k).erase j = (S.filter fun k ↦ y k).erase j := by
    ext k
    by_cases hk : k = j
    · simp [hk]
    · simp [hc k hk, hk]
  have hl (z : J → Bool) : ((S.filter fun k ↦ z k).erase j).card ≤
      (S.filter fun k ↦ z k).card := card_erase_le
  have hu (z : J → Bool) : (S.filter fun k ↦ z k).card ≤
      ((S.filter fun k ↦ z k).erase j).card + 1 := by
    rw [card_erase_eq_ite]
    split <;> omega
  have hx := hu x
  have hy := hu y
  have hx' := hl x
  have hy' := hl y
  rw [he] at hx hx'
  rw [abs_le]
  constructor
  · have hh : ((S.filter fun k ↦ y k).card : ℝ) ≤ (S.filter fun k ↦ x k).card + (1 : ℝ) := by
      exact_mod_cast (show (S.filter fun k ↦ y k).card ≤ (S.filter fun k ↦ x k).card + 1 by omega)
    linarith
  · have hh : ((S.filter fun k ↦ x k).card : ℝ) ≤ (S.filter fun k ↦ y k).card + (1 : ℝ) := by
      exact_mod_cast (show (S.filter fun k ↦ x k).card ≤ (S.filter fun k ↦ y k).card + 1 by omega)
    linarith

end LinearArboricity.Sampling
