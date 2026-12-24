import LinearArboricity.SamplingScale

/-!
# Weighted bipartite copies and their cuts, §3.5

The type X indexes actual vertices. Its map to U can omit rows, or assign
the same row to several vertices with different masses. The type Y plays
the same role on the other side.
-/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

variable {U V X Y : Type*}

structure Side (U X : Type*) where
  row : X → U
  mass : X → ℝ
  pos : ∀ x, 0 < mass x

noncomputable def phi (x : ℝ) : ℝ := min 3 (max 0 (2*x - 1))

theorem phi_range (x : ℝ) : 0 ≤ phi x ∧ phi x ≤ 3 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem phi_bound {x : ℝ} (hx : 0 ≤ x) : phi x ≤ 2*x :=
  (min_le_right _ _).trans (max_le (by linarith) (by linarith))

theorem phi_zero {x : ℝ} (hx : x ≤ 1/2) : phi x = 0 := by
  rw [phi, max_eq_left (by linarith), min_eq_right (by norm_num)]

theorem phi_lipschitz (x y : ℝ) : |phi x - phi y| ≤ 2 * |x - y| := by
  have hn := abs_nonneg (x-y)
  have he := le_abs_self (x-y)
  have he' := neg_le_abs (x-y)
  unfold phi
  rw [abs_le]
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

def transpose (W : U → V → ℝ) : V → U → ℝ := fun v u ↦ W u v

noncomputable def total (L : Side U X) (T : Finset X) := ∑ x ∈ T, L.mass x

noncomputable def grouped (L : Side U X) (T : Finset X) (u : U) :=
  ∑ x ∈ T.filter (fun x ↦ L.row x = u), L.mass x

noncomputable def level (W : U → V → ℝ) (R : Side V Y) (S : Finset Y) (u : U) :=
  ∑ y ∈ S, W u (R.row y) * R.mass y

noncomputable def rect (W : U → V → ℝ) (L : Side U X) (R : Side V Y)
    (T : Finset X) (S : Finset Y) :=
  ∑ x ∈ T, L.mass x * level W R S (L.row x)

theorem total_nonneg (L : Side U X) (T : Finset X) : 0 ≤ total L T :=
  sum_nonneg fun x _ ↦ (L.pos x).le

theorem grouped_nonneg (L : Side U X) (T : Finset X) (u : U) : 0 ≤ grouped L T u :=
  sum_nonneg fun x _ ↦ (L.pos x).le

theorem level_nonneg {W : U → V → ℝ} (hw : ∀ u v, 0 ≤ W u v)
    (R : Side V Y) (S : Finset Y) (u : U) : 0 ≤ level W R S u :=
  sum_nonneg fun y _ ↦ mul_nonneg (hw _ _) (R.pos y).le

theorem rect_nonneg {W : U → V → ℝ} (hw : ∀ u v, 0 ≤ W u v)
    (L : Side U X) (R : Side V Y) (T : Finset X) (S : Finset Y) : 0 ≤ rect W L R T S :=
  sum_nonneg fun x _ ↦ mul_nonneg (L.pos x).le (level_nonneg hw _ _ _)

theorem grouped_sum [Fintype U] (L : Side U X) (T : Finset X) :
    ∑ u, grouped L T u = total L T := sum_fiberwise T L.row L.mass

theorem grouped_mul [Fintype U] (L : Side U X) (T : Finset X) (f : U → ℝ) :
    ∑ u, grouped L T u * f u = ∑ x ∈ T, L.mass x * f (L.row x) := by
  rw [← sum_fiberwise T L.row (fun x ↦ L.mass x * f (L.row x))]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [grouped, sum_mul]
  exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]

theorem grouped_level [Fintype V] (W : U → V → ℝ) (R : Side V Y) (S : Finset Y) (u : U) :
    ∑ v, W u v * grouped R S v = level W R S u := by
  simp_rw [mul_comm (W u _)]
  rw [grouped_mul]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem rect_swap (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (T : Finset X) (S : Finset Y) :
    rect W L R T S = rect (transpose W) R L S T := by
  simp only [rect, level, mul_sum, transpose]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

variable [Fintype X] [Fintype Y]

noncomputable def crossing (W : U → V → ℝ) (L : Side U X) (R : Side V Y)
    (T : Finset X) (S : Finset Y) :=
  rect W L R T Sᶜ + rect W L R Tᶜ S

/-- Trivial cuts have zero smaller mass, so the inequality also covers them. -/
def Expands (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (γ : ℝ) :=
  ∀ T S, γ * min (total L T + total R S) (total L Tᶜ + total R Sᶜ) ≤ crossing W L R T S

/-- The factor multiplying each individual mass in its weighted degree. -/
def Close (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (ε : ℝ) :=
  ∀ x, 1 - ε ≤ level W R univ (L.row x) ∧ level W R univ (L.row x) ≤ 1 + ε

structure Balanced (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (ε : ℝ) : Prop where
  left : Close W L R ε
  right : Close (transpose W) R L ε

variable {W : U → V → ℝ} {L : Side U X} {R : Side V Y} {γ ε : ℝ}

theorem Balanced.swap (a : Balanced W L R ε) : Balanced (transpose W) R L ε :=
  ⟨a.right, a.left⟩

theorem crossing_swap (W : U → V → ℝ) (L : Side U X) (R : Side V Y)
    (T : Finset X) (S : Finset Y) :
    crossing W L R T S = crossing (transpose W) R L S T := by
  rw [crossing, crossing, rect_swap W, rect_swap W, add_comm]

theorem crossing_compl (W : U → V → ℝ) (L : Side U X) (R : Side V Y)
    (T : Finset X) (S : Finset Y) : crossing W L R Tᶜ Sᶜ = crossing W L R T S := by
  rw [crossing, crossing, compl_compl, compl_compl, add_comm]

theorem Expands.swap (a : Expands W L R γ) : Expands (transpose W) R L γ := by
  intro S T
  rw [← crossing_swap, add_comm (total R S), add_comm (total R Sᶜ)]
  exact a T S

omit [Fintype X] in
theorem level_add_compl (W : U → V → ℝ) (R : Side V Y) (S : Finset Y) (u : U) :
    level W R S u + level W R Sᶜ u = level W R univ u := sum_add_sum_compl _ _

omit [Fintype X] in
theorem rect_split_left (W : U → V → ℝ) (L : Side U X) (R : Side V Y) (T : Finset X) (S : Finset Y) :
    rect W L R T S + rect W L R T Sᶜ = rect W L R T univ := by
  rw [rect, rect, ← sum_add_distrib, rect]
  exact sum_congr rfl fun x _ ↦ by rw [← mul_add, level_add_compl]

omit [Fintype X] in
theorem Close.row_bounds (a : Close W L R ε) (T : Finset X) :
    (1 - ε) * total L T ≤ rect W L R T univ ∧ rect W L R T univ ≤ (1 + ε) * total L T := by
  simp only [total, rect, mul_sum]
  exact ⟨sum_le_sum fun x _ ↦ by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (a x).1 (L.pos x).le,
    sum_le_sum fun x _ ↦ by rw [mul_comm (1 + ε)]; exact mul_le_mul_of_nonneg_left (a x).2 (L.pos x).le⟩

theorem Balanced.column_bounds (a : Balanced W L R ε) (S : Finset Y) :
    (1 - ε) * total R S ≤ rect W L R univ S ∧ rect W L R univ S ≤ (1 + ε) * total R S := by
  rw [rect_swap]
  exact a.right.row_bounds S

end LinearArboricity.Cut
