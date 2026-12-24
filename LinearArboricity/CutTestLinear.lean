import LinearArboricity.CutTestFailure

/-! From the squared influences of linear forms to all cut tests, §9.1. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

open Sampling

variable {U V J A : Type*} [Fintype U] [Fintype V] [Fintype J]
    {W : U → V → ℝ} {r t b : ℝ} {k : ℕ} {g : U → ℝ} {ξ : (J → A) → U → ℝ}

theorem Bounds.squares (w : Bounds W r t) (hg : g ∈ vectors W t k) :
    ∑ u, g u ^ 2 ≤ 18*r*k*√t := by
  obtain ⟨hl, hs⟩ := w.vector_bounds hg
  let S := univ.filter fun u ↦ g u ≠ 0
  calc
    _ = ∑ u ∈ S, g u ^ 2 := by
      symm
      refine sum_subset (filter_subset _ _) fun u _ h ↦ ?_
      simp [S] at h
      simp [h]
    _ ≤ ∑ _u ∈ S, (3:ℝ)^2 :=
      sum_le_sum fun u _ ↦ pow_le_pow_left₀ (hl u).1 (hl u).2 _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      linarith only [hs]

theorem Bounds.influences (w : Bounds W r t) (hg : g ∈ vectors W t k)
    (hb : 0 ≤ b) (hs : 18*b ≤ r^9)
    (hl : ∃ f : J → ℝ, Changes (fun x ↦ ∑ u, g u * ξ x u) univ f ∧
      ∑ j, f j ^ 2 ≤ b * ∑ u, g u ^ 2) : Influences r t k g ξ := by
  obtain ⟨f, hf, he⟩ := hl
  have hr := w.pos
  exact ⟨f, hf, he.trans ((mul_le_mul_of_nonneg_left (w.squares hg) hb).trans (by
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ r*k*√t by positivity)]))⟩

end LinearArboricity.Cut
