import LinearArboricity.CutTransferBasic

/-! The finite families of linear tests from §3.6. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

variable {U V : Type*} [Fintype U] [Fintype V] {W : U → V → ℝ} {r t : ℝ} {k : ℕ}

structure Bounds (W : U → V → ℝ) (r t : ℝ) : Prop where
  large : 2 ≤ r
  size : r^100 ≤ t
  columns : (Fintype.card V : ℝ) ≤ exp r
  nonneg : ∀ u v, 0 ≤ W u v
  entries : ∀ u v, W u v ≤ r / t
  sums : ∀ v, ∑ u, W u v ≤ r

noncomputable def column (W : U → V → ℝ) (t : ℝ) (v : Option V) (u : U) : ℝ :=
  match v with
  | none => 0
  | some v => √t * W u v

noncomputable def vector (W : U → V → ℝ) (t : ℝ) (f : Fin k → Option V) (u : U) :=
  ∑ i, column W t (f i) u

noncomputable def vectors (W : U → V → ℝ) (t : ℝ) (k : ℕ) :=
  univ.image fun f : Fin k → Option V ↦ fun u ↦ phi (vector W t f u)

noncomputable def mixture (W : U → V → ℝ) (s : V → ℝ) (u : U) := ∑ v, W u v * s v

noncomputable def active (x : U → ℝ) := univ.filter fun u ↦ phi (x u) ≠ 0

def Tests (W : U → V → ℝ) (r t : ℝ) (m : ℕ) (ξ : U → ℝ) :=
  ∀ k : ℕ, 0 < k → k ≤ m → ∀ g ∈ vectors W t k, |∑ u, g u * ξ u| ≤ 1/r^6 * k * √t

omit [Fintype V] in
theorem active_bound (x : U → ℝ) (hx : ∀ u, 0 ≤ x u) :
    ((active x).card : ℝ) ≤ 2 * ∑ u, x u := by
  calc
    _ = ∑ _u ∈ active x, (1 : ℝ) := by simp
    _ ≤ ∑ u ∈ active x, 2 * x u := by
      refine sum_le_sum fun u hu ↦ ?_
      have he : ¬ x u ≤ 1/2 := fun h ↦ (mem_filter.mp hu).2 (phi_zero h)
      linarith
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ ↦
        mul_nonneg (by norm_num) (hx u)

namespace Bounds

variable (b : Bounds W r t)
include b

theorem pos : 0 < r := by linarith only [b.large]
theorem one : 1 ≤ r := by linarith only [b.large]
theorem time : 0 < t := (pow_pos b.pos _).trans_le b.size

theorem root : r^50 ≤ √t := by
  rw [← Real.sqrt_sq (pow_nonneg b.pos.le 50), ← pow_mul]
  exact Real.sqrt_le_sqrt b.size

theorem column_nonneg (v : Option V) (u : U) : 0 ≤ column W t v u := by
  cases v with
  | none => exact le_rfl
  | some v => exact mul_nonneg (Real.sqrt_nonneg _) (b.nonneg u v)

theorem column_sum (v : Option V) : ∑ u, column W t v u ≤ √t * r := by
  cases v with
  | none => simpa [column] using mul_nonneg (Real.sqrt_nonneg t) b.pos.le
  | some v =>
    simp only [column, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (b.sums v) (Real.sqrt_nonneg _)

theorem column_sq (v : Option V) : ∑ u, (column W t v u)^2 ≤ r^2 := by
  cases v with
  | none => simpa [column] using sq_nonneg r
  | some v =>
    calc
      _ ≤ ∑ u, r * W u v := by
        refine sum_le_sum fun u _ ↦ ?_
        rw [column, mul_pow, Real.sq_sqrt b.time.le, sq, ← mul_assoc, mul_comm t]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ b.time).mp (b.entries u v)) (b.nonneg u v)
      _ ≤ _ := by rw [← mul_sum, sq]; exact mul_le_mul_of_nonneg_left (b.sums v) b.pos.le

theorem vector_sum (f : Fin k → Option V) : ∑ u, vector W t f u ≤ r * k * √t := by
  unfold vector
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i _ ↦ b.column_sum (f i)) ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  exact le_of_eq (by ring)

theorem vector_active (f : Fin k → Option V) :
    ((active (vector W t f)).card : ℝ) ≤ 2*r*k*√t := by
  have hn (u) : 0 ≤ vector W t f u := sum_nonneg fun _ _ ↦ b.column_nonneg _ _
  exact (active_bound _ hn).trans (by linarith only [b.vector_sum f])

theorem vectors_card (k : ℕ) : ((vectors W t k).card : ℝ) ≤ exp (2*r*k) := by
  have he : (Fintype.card V : ℝ) + 1 ≤ exp (2*r) := by
    have hu : 2 ≤ exp r := by linarith only [Real.add_one_le_exp r, b.large]
    rw [two_mul, exp_add]
    nlinarith only [hu, b.columns]
  refine le_trans (Nat.cast_le.mpr card_image_le) ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one, mul_comm _ (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) he _

theorem vector_bounds {g : U → ℝ} (hg : g ∈ vectors W t k) :
    (∀ u, 0 ≤ g u ∧ g u ≤ 3) ∧ ((univ.filter fun u ↦ g u ≠ 0).card : ℝ) ≤ 2*r*k*√t := by
  obtain ⟨f, _, rfl⟩ := mem_image.mp hg
  exact ⟨fun u ↦ phi_range _, b.vector_active f⟩

theorem mixture_sum {s : V → ℝ} (hs : ∀ v, 0 ≤ s v) :
    ∑ u, mixture W s u ≤ r * ∑ v, s v := by
  unfold mixture
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun v _ ↦ by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (b.sums v) (hs v)

end Bounds
end LinearArboricity.Cut
