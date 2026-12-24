import LinearArboricity.CutTransferBasic

/-! Best placement of the left vertices for a fixed subset of the right side. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

variable {U V X Y : Type*} [Fintype X] [Fintype Y]
    {W : U → V → ℝ} {L : Side U X} {R : Side V Y} {ε : ℝ}

noncomputable def best (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (S : Finset Y) :=
  ∑ x, L.mass x * min (level W R S (L.row x)) (level W R Sᶜ (L.row x))

noncomputable def correction (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (S : Finset Y) :=
  ∑ x, L.mass x * phi (level W R S (L.row x))

theorem crossing_eq (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (T : Finset X) (S : Finset Y) :
    crossing W L R T S = ∑ x, L.mass x *
      (if x ∈ T then level W R Sᶜ (L.row x) else level W R S (L.row x)) := by
  let f (x) := L.mass x * (if x ∈ T then level W R Sᶜ (L.row x) else level W R S (L.row x))
  rw [← sum_add_sum_compl T f]
  unfold crossing
  refine congrArg₂ (· + ·) (sum_congr rfl fun x hx ↦ ?_) (sum_congr rfl fun x hx ↦ ?_)
  · simp [f, hx]
  · simp [f, mem_compl.mp hx]

theorem best_lower (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (T : Finset X) (S : Finset Y) :
    best W L R S ≤ crossing W L R T S := by
  rw [crossing_eq]
  refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (L.pos x).le
  split <;> first | exact min_le_left _ _ | exact min_le_right _ _

theorem best_attained (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (S : Finset Y) :
    ∃ T, crossing W L R T S = best W L R S := by
  refine ⟨univ.filter fun x ↦ level W R Sᶜ (L.row x) ≤ level W R S (L.row x), ?_⟩
  rw [crossing_eq, best]
  apply sum_congr rfl
  intro x _
  simp only [mem_filter, mem_univ, true_and]
  split
  · rename_i h
    rw [min_eq_right h]
  · rename_i h
    rw [min_eq_left (le_of_not_ge h)]

private theorem row_approx {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 24) (hl : 1 - ε ≤ x + y) (hu : x + y ≤ 1 + ε) :
    |min x y - (x - phi x)| ≤ 4 * ε * x := by
  by_cases hs : x ≤ 1/4
  · rw [min_eq_left (by linarith : x ≤ y), phi_zero (by linarith), sub_zero, sub_self, abs_zero]
    positivity
  have hh : ε ≤ 4 * ε * x := by linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hs) he]
  refine le_trans ?_ hh
  rw [phi, min_eq_right (max_le (by norm_num) (by linarith : 2*x-1 ≤ 3)), abs_le]
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

theorem Balanced.best_error (a : Balanced W L R ε) (hw : ∀ u v, 0 ≤ W u v)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 24) (S : Finset Y) :
    |best W L R S - (total R S - correction W L R S)| ≤ 6 * ε * total R S := by
  have h (x) := a.left x
  have hb : |best W L R S - (rect W L R univ S - correction W L R S)| ≤
      4 * ε * rect W L R univ S := by
    rw [best, correction, rect, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun x _ ↦ ?_)
    have hx := level_nonneg hw R S (L.row x)
    have hy := level_nonneg hw R Sᶜ (L.row x)
    have ha := h x
    rw [← level_add_compl W R S] at ha
    rw [← mul_sub, ← mul_sub, abs_mul, abs_of_pos (L.pos x), mul_left_comm (4*ε)]
    exact mul_le_mul_of_nonneg_left (row_approx hx hy he he' ha.1 ha.2) (L.pos x).le
  have hs := total_nonneg R S
  obtain ⟨hl, hu⟩ := a.column_bounds S
  have hm : rect W L R univ S ≤ 5/4 * total R S :=
    hu.trans (mul_le_mul_of_nonneg_right (by linarith) hs)
  rw [abs_le]
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  have hh := mul_le_mul_of_nonneg_left hm he
  constructor <;> linarith only [hb₁, hb₂, hh, hl, hu]

end LinearArboricity.Cut
