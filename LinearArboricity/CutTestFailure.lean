import LinearArboricity.CutTestSum
import LinearArboricity.CutTestMoment

/-! Probability that any one of the cut tests fails. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

open Sampling LocalLemma

variable {U V J A : Type*} [Fintype U] [Fintype V] [Fintype J] [Fintype A]
    {W : U → V → ℝ} {r t : ℝ} {k m : ℕ} {p : J → A → ℝ}
    {ξ : (J → A) → U → ℝ} {g : U → ℝ}

def Failed (r t : ℝ) (k : ℕ) (g ξ : U → ℝ) :=
  1/r^6 * k * √t < |∑ u, g u * ξ u|

def Influences (r t : ℝ) (k : ℕ) (g : U → ℝ) (ξ : (J → A) → U → ℝ) :=
  ∃ c : J → ℝ, Changes (fun x ↦ ∑ u, g u * ξ x u) univ c ∧
    ∑ j, c j ^ 2 ≤ r^10 * k * √t

omit [Fintype V] in
theorem test_fails (hr : 0 < r) (hw : ∀ j a, 0 ≤ p j a) (hs : ∀ j, ∑ a, p j a = 1)
    (hz : ∀ u, mean (weight p) (fun x ↦ ξ x u) = 0)
    (hi : Influences r t k g ξ) :
    mean (weight p) (fun x ↦ if Failed r t k g (ξ x) then 1 else 0) ≤
      testWeight r t k ^ 2 := by
  obtain ⟨c, hc, hv⟩ := hi
  let f (x : J → A) := ∑ u, g u * ξ x u
  have he : mean (weight p) f = 0 := by
    unfold f mean
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun u _ ↦ ?_
    change mean (weight p) (fun x ↦ g u * ξ x u) = 0
    rw [mul_mean, hz, mul_zero]
  have hu : 2 * k * √t / r^22 + (4/r^16)^2/8 * (∑ j, c j ^ 2) ≤
      (4/r^16) * (1/r^6 * k * √t) := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by positivity))) ?_
    exact le_of_eq (by field_simp; ring)
  rw [testWeight_sq]
  refine hoeffding_tail hw hs (f := f) (fun x y h ↦ congrArg f
    (funext fun j ↦ h j (mem_univ _))) hc (by positivity) hu _ ?_
  intro x hx
  rw [he, sub_zero]
  exact le_of_lt hx

omit [Fintype U] [Fintype V] [Fintype J] [Fintype A] in
theorem mean_sum {B I : Type*} [Fintype B] (w : B → ℝ) (s : Finset I) (f : B → I → ℝ) :
    mean w (fun x ↦ ∑ i ∈ s, f x i) = ∑ i ∈ s, mean w (fun x ↦ f x i) := by
  simp only [mean, mul_sum]
  exact sum_comm

theorem Bounds.fails (b : Bounds W r t) (hw : ∀ j a, 0 ≤ p j a)
    (hs : ∀ j, ∑ a, p j a = 1) (hz : ∀ u, mean (weight p) (fun x ↦ ξ x u) = 0)
    (hi : ∀ k, 0 < k → k ≤ m → ∀ g ∈ vectors W t k, Influences r t k g ξ) :
    mean (weight p) (fun x ↦ if Tests W r t m (ξ x) then 0 else 1) ≤
      exp (-(√t/(2*r^22))) := by
  let F (x : J → A) (j : ℕ) (g : U → ℝ) : ℝ := if Failed r t (j+1) g (ξ x) then 1 else 0
  have hn x j g : 0 ≤ F x j g := by unfold F; split <;> norm_num
  have hL (x) : (if Tests W r t m (ξ x) then 0 else 1 : ℝ) ≤
      ∑ j ∈ range m, ∑ g ∈ vectors W t (j+1), F x j g := by
    split
    · exact sum_nonneg fun j _ ↦ sum_nonneg fun g _ ↦ hn x j g
    · rename_i h
      unfold Tests at h
      push Not at h
      obtain ⟨_ | j, hj, hj', g, hg, hf⟩ := h
      · exact False.elim (Nat.lt_irrefl _ hj)
      have hd : F x j g = 1 := if_pos hf
      rw [← hd]
      refine le_trans (single_le_sum (f := F x j) (fun g _ ↦ hn x j g) hg) ?_
      exact single_le_sum (f := fun i ↦ ∑ g ∈ vectors W t (i+1), F x i g)
        (fun i _ ↦ sum_nonneg fun g _ ↦ hn x i g) (mem_range.mpr hj')
  refine le_trans (mean_le (fun _ ↦ prod_nonneg fun _ _ ↦ hw _ _) hL) ?_
  rw [mean_sum]
  refine le_trans ?_ (b.weight_sum m)
  refine sum_le_sum fun j hj ↦ ?_
  rw [mean_sum]
  refine sum_le_sum fun g hg ↦ ?_
  have h := test_fails b.pos hw hs hz (hi _ (Nat.succ_pos j) (mem_range.mp hj) g hg)
  exact h.trans (by
    rw [sq]
    exact mul_le_of_le_one_right (testWeight_pos _ _ _).le (b.cost_le_one (Nat.succ_pos j)))

end LinearArboricity.Cut
