import LinearArboricity.Intersect
import LinearArboricity.CheckedLaw
import LinearArboricity.TestScale

/-! The squared errors for disjoint supports add. Consequently
testing intersecting families suffices for the bound on every
small family in (variance). -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest

universe u

variable {W V J I : Type u} [Fintype W] [Fintype V] [Fintype J] [Fintype I]
    {U : J → Finset V} {A B P : Finset J} {w : J → ℝ}
    {a : J → V → ℝ} {k b : ℝ} {n : ℕ}

noncomputable def square (a : J → V → ℝ) (P : Finset J) :=
  ∑ v, (∑ j ∈ P, a j v)^2

theorem join_square (h : ∀ j v, v ∉ U j → a j v = 0)
    (hd : Disjoint A B) (hs : ∀ x ∈ A, ∀ y ∈ B, y ∉ meet U x) :
    square a (A ∪ B) = square a A + square a B := by
  unfold square
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [sum_union hd]
  by_cases hv : ∃ j ∈ A, v ∈ U j
  · obtain ⟨j,hj,hv⟩ := hv
    have hh : ∑ l ∈ B, a l v = 0 := by
      exact sum_eq_zero fun l hl => h _ _ (fun h' =>
        hs _ hj _ hl (mem_filter.mpr ⟨mem_univ _,v,hv,h'⟩))
    simp [hh]
  · push Not at hv
    have hh : ∑ j ∈ A, a j v = 0 := sum_eq_zero fun j hj => h _ _ (hv j hj)
    simp [hh]

theorem squares (h : ∀ j v, v ∉ U j → a j v = 0)
    (ht : ∀ Q ⊆ P, Q.Nonempty → Linked (meet U) Q →
      square a Q ≤ 2*b*(∑ j ∈ Q, w j)*k^(-(3:ℝ)/4)) :
    square a P ≤ 2*b*(∑ j ∈ P, w j)*k^(-(3:ℝ)/4) := by
  refine all_linked (fun Q => square a Q ≤ 2*b*(∑ j ∈ Q, w j)*k^(-(3:ℝ)/4))
    (by simp [square]) ?_ ht
  intro A B hd hs ha hb
  rw [join_square h hd hs,sum_union hd,mul_add,add_mul]
  exact add_le_add ha hb

noncomputable def raised (c : J → V → W → ℝ) (k : ℝ) (x : W → Bool) :=
  fun j v => inc (c j) k x v

omit [Fintype J] in
theorem energy_eq (c : J → V → W → ℝ) (k : ℝ) (x : W → Bool) (P : Finset J) :
    energy (fun v z => ∑ j ∈ P, c j v z) k x = square (raised c k x) P := by
  apply sum_congr rfl
  intro v _
  unfold raised inc delta
  simp only [sum_mul]
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

end LinearArboricity.Fragments
