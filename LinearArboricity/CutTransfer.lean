import LinearArboricity.CutTransferMin

/-! Changing the left side of a weighted copy, §3.5. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

variable {U V X Y X' : Type*} [Fintype X] [Fintype Y] [Fintype X']
    {W : U → V → ℝ} {L : Side U X} {R : Side V Y} {L' : Side U X'} {γ ε δ : ℝ}

theorem Expands.best (a : Expands W L R γ) (hg : 0 ≤ γ) {S : Finset Y}
    (hs : total R S ≤ total R Sᶜ) : γ * total R S ≤ best W L R S := by
  obtain ⟨T, ht⟩ := best_attained W L R S
  rw [← ht]
  exact le_trans (mul_le_mul_of_nonneg_left (le_min
    (le_add_of_nonneg_left (total_nonneg _ _))
    (hs.trans (le_add_of_nonneg_left (total_nonneg _ _)))) hg) (a T S)

private theorem side_bound (a : Balanced W L' R ε) (hw : ∀ u v, 0 ≤ W u v)
    (he : ε ≤ 1 / 24) (T : Finset X') (S : Finset Y) :
    (1 - 1/24) * total L' T - (1 + 1/24) * total R S ≤ crossing W L' R T S := by
  have hl := a.left.row_bounds T
  have hr := a.column_bounds S
  have ht : rect W L' R T S + rect W L' R Tᶜ S = rect W L' R univ S :=
    sum_add_sum_compl _ _
  rw [crossing]
  linarith only [ht, hl.1, hr.2, rect_nonneg hw L' R Tᶜ S,
    rect_split_left W L' R T S, mul_le_mul_of_nonneg_right he (total_nonneg L' T),
    mul_le_mul_of_nonneg_right he (total_nonneg R S)]

theorem changing_side (hw : ∀ u v, 0 ≤ W u v) (hg : 0 < γ) (hg' : γ ≤ 1)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hsmall : 12*ε + δ ≤ γ / 2)
    (a : Balanced W L R ε) (a' : Balanced W L' R ε)
    (change : ∀ S, |correction W L' R S - correction W L R S| ≤ δ * total R S)
    (expand : Expands W L R γ) : Expands W L' R (γ / 8) := by
  have he' : ε ≤ 1 / 24 := by linarith
  have h (T : Finset X') (S : Finset Y) (hs : total R S ≤ total R Sᶜ) :
      γ / 8 * (total L' T + total R S) ≤ crossing W L' R T S := by
    have hu := total_nonneg R S
    by_cases hT : total L' T ≤ 3 * total R S
    · have h₁ := (abs_le.mp (a.best_error hw he he' S)).2
      have h₂ := (abs_le.mp (a'.best_error hw he he' S)).1
      have h₃ := (abs_le.mp (change S)).2
      linarith only [h₁, h₂, h₃, best_lower W L' R T S, expand.best hg.le hs,
        mul_le_mul_of_nonneg_right hsmall hu, mul_le_mul_of_nonneg_left hT hg.le]
    · have hp := add_nonneg (total_nonneg L' T) hu
      linarith only [side_bound a' hw he' T S, hu, hT, mul_le_mul_of_nonneg_right hg' hp]
  intro T S
  rcases le_total (total R S) (total R Sᶜ) with hs | hs
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) (h T S hs)
  · have hb := h Tᶜ Sᶜ (by rw [compl_compl]; exact hs)
    rw [crossing_compl] at hb
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hb

variable [Fintype U]

noncomputable def response (W : U → V → ℝ) (R : Side V Y) (ξ : U → ℝ) (S : Finset Y) :=
  ∑ u, ξ u * phi (level W R S u)

omit [Fintype Y] in
theorem correction_diff (W : U → V → ℝ) (L : Side U X) (L' : Side U X') (R : Side V Y)
    (S : Finset Y) :
    correction W L' R S - correction W L R S =
      response W R (fun u ↦ grouped L' univ u - grouped L univ u) S := by
  simp only [response, sub_mul, sum_sub_distrib, grouped_mul, correction]

theorem changing_rows (hw : ∀ u v, 0 ≤ W u v) (hg : 0 < γ) (hg' : γ ≤ 1)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hsmall : 12*ε + δ ≤ γ / 2)
    (a : Balanced W L R ε) (a' : Balanced W L' R ε)
    (change : ∀ S, |response W R (fun u ↦ grouped L' univ u - grouped L univ u) S| ≤ δ * total R S)
    (expand : Expands W L R γ) : Expands W L' R (γ / 8) := by
  apply changing_side hw hg hg' he hd hsmall a a' _ expand
  intro S
  rw [correction_diff]
  exact change S

omit [Fintype Y] in
theorem deterministic (hw : ∀ u v, 0 ≤ W u v) (R : Side V Y)
    (ξ : U → ℝ) (hξ : ∀ v, ∑ u, |ξ u| * W u v ≤ δ) (S : Finset Y) :
    |response W R ξ S| ≤ 2 * δ * total R S := by
  calc
    _ ≤ ∑ u, |ξ u * phi (level W R S u)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ u, |ξ u| * (2 * level W R S u) := by
      refine sum_le_sum fun u _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (phi_range _).1]
      exact mul_le_mul_of_nonneg_left (phi_bound (level_nonneg hw R S u)) (abs_nonneg _)
    _ = ∑ y ∈ S, 2 * (∑ u, |ξ u| * W u (R.row y)) * R.mass y := by
      simp only [level, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := by
      rw [total, mul_sum]
      exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hξ _) (by norm_num)) (R.pos y).le

end LinearArboricity.Cut
