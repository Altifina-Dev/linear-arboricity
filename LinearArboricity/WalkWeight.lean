import LinearArboricity.Price

/-! One orientation of a sparse ball suffices to weight its walks. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {d L : ℝ} {h : V → ℕ}

noncomputable def weights (L : ℝ) (h : V → ℕ) (x y : V) :=
  if h x < h y then L ^ 5 else 1 / L ^ 5

theorem make_weights (hl : 0 < L)
    (hd : ∀ x, (G.degree x : ℝ) ≤ d)
    (hh : ∀ x ∈ U, ∀ y ∈ U, h x = h y → x = y)
    (ho : ∀ x ∈ U, ((ahead G U h x).card : ℝ) ≤ d / L ^ 10)
    (hp : 0 ≤ d) : Weights G U (weights L h) (2 * d / L ^ 5) := by
  refine ⟨by positivity, fun x y => by unfold weights; split <;> positivity, ?_, ?_⟩
  · intro x hx y hy he
    have hn : h x ≠ h y := fun eq => he.ne (hh x hx y hy eq)
    rcases lt_or_gt_of_ne hn with h | h
    · simp [weights,h,h.not_gt,ne_of_gt hl]
    · simp [weights,h,h.not_gt,ne_of_gt hl]
  · intro x hx
    let S := G.neighborFinset x ∩ U
    have hs : (S.card : ℝ) ≤ d :=
      (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hd x)
    calc
      _ ≤ ∑ y ∈ S, ((if h x < h y then L ^ 5 else 0) + 1 / L ^ 5) := by
        refine sum_le_sum fun y _ => ?_
        unfold weights
        split
        · exact le_add_of_nonneg_right (by positivity)
        · simp
      _ = (ahead G U h x).card * L ^ 5 + S.card * (1 / L ^ 5) := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
        rfl
      _ ≤ d / L ^ 10 * L ^ 5 + d * (1 / L ^ 5) :=
        add_le_add (mul_le_mul_of_nonneg_right (ho x hx) (by positivity))
          (mul_le_mul_of_nonneg_right hs (by positivity))
      _ = _ := by field_simp; ring

end LinearArboricity.Potential
