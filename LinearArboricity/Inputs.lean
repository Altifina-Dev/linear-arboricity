import LinearArboricity.LocalLemma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independent finite inputs for §3.2. Exchange the coordinates read by one
variable between two independent outcomes. This preserves the product weight. -/

open Finset
open scoped Classical

namespace LinearArboricity.LocalLemma

variable {ι J K : Type*} {A : J → Type*} [Fintype J] [∀ j, Fintype (A j)]

noncomputable def weight (p : ∀ j, A j → ℝ) (x : ∀ j, A j) : ℝ := ∏ j, p j (x j)

theorem weight_sum {p : ∀ j, A j → ℝ} (ht : ∀ j, ∑ a, p j a = 1) :
    ∑ x, weight p x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum, show (fun j => ∑ a, p j a) = fun _ => (1 : ℝ) from funext ht]
  simp

noncomputable def mix (s : Finset J) (x y : ∀ j, A j) : ∀ j, A j :=
  fun j => if j ∈ s then y j else x j

noncomputable def flip (s : Finset J) (z : (∀ j, A j) × (∀ j, A j)) :
    (∀ j, A j) × (∀ j, A j) := (mix s z.1 z.2, mix s z.2 z.1)

omit [Fintype J] [∀ j, Fintype (A j)] in
theorem invol (s : Finset J) :
    Function.Involutive (flip (A := A) s) := by
  intro z
  apply Prod.ext <;> funext j <;> by_cases hj : j ∈ s <;> simp [flip, mix, hj]

omit [∀ j, Fintype (A j)] in
theorem weight_flip (p : ∀ j, A j → ℝ) (s : Finset J) (z : (∀ j, A j) × (∀ j, A j)) :
    weight p (flip s z).1 * weight p (flip s z).2 = weight p z.1 * weight p z.2 := by
  unfold weight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by by_cases hj : j ∈ s <;> simp [flip, mix, hj, mul_comm]

theorem product_independence (p : ∀ j, A j → ℝ) (ht : ∀ j, ∑ a, p j a = 1)
    (X : ι → (∀ j, A j) → ℝ) (read : ι → Finset J)
    (hx : ∀ i x y, (∀ j ∈ read i, x j = y j) → X i x = X i y)
    (N : ι → Finset ι)
    (hN : ∀ i k, i ≠ k → i ∉ N k → Disjoint (read i) (read k)) :
    IndependentOff X (weight p) N := by
  intro k Y hY
  let Ω := ∀ j, A j
  let w := weight p
  let T (z : Ω × Ω) := (w z.1 * X k z.1) * (w z.2 * Y z.2)
  have he (z : Ω × Ω) : T (flip (read k) z) = w z.1 * (w z.2 * (X k z.2 * Y z.2)) := by
    have h1 : X k (flip (read k) z).1 = X k z.2 :=
      hx _ _ _ fun j hj => by simp [flip, mix, hj]
    have h2 : Y (flip (read k) z).2 = Y z.2 := by
      apply hY
      intro i hik hi
      apply hx
      intro j hj
      have hh := disjoint_left.mp (hN i k hik hi) hj
      simp [flip, mix, hh]
    unfold T w
    rw [h1, h2, mul_mul_mul_comm, weight_flip, mul_assoc]
  have h := Equiv.sum_comp (invol (A := A) (read k)).toPerm T
  change (∑ z : Ω × Ω, T (flip (read k) z)) = ∑ z : Ω × Ω, T z at h
  simp_rw [he] at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  have hw : ∑ i : Ω, w i = 1 := weight_sum ht
  simp only [T, ← mul_sum, ← sum_mul] at h
  rw [hw, one_mul] at h
  exact h

theorem independent_inputs [Fintype ι] [Fintype K] (g : ι → K)
    (p : ∀ j, A j → ℝ) (hw : ∀ j a, 0 ≤ p j a) (ht : ∀ j, ∑ a, p j a = 1)
    (X : ι → (∀ j, A j) → ℝ) (hx : ∀ i x, 0 ≤ X i x)
    (read : ι → Finset J)
    (hread : ∀ i x y, (∀ j ∈ read i, x j = y j) → X i x = X i y)
    (N : ι → Finset ι) (hg : ∀ i k, i ≠ k → g i = g k → i ∈ N k)
    (hN : ∀ i k, i ≠ k → i ∉ N k → Disjoint (read i) (read k))
    (β : ι → ℝ) (hb : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hp : ∀ i, mean (weight p) (X i) ≤ β i * ∏ j ∈ N i, (1 - β j)) :
    ∃ x, 0 < weight p x ∧ ∀ k, (∑ i with g i = k, X i x) < 1 :=
  for_sums g X hx _ (fun x => prod_nonneg fun j _ => hw j (x j))
    (weight_sum ht) N hg (product_independence p ht X read hread N hN) β hb hp

end LinearArboricity.LocalLemma
