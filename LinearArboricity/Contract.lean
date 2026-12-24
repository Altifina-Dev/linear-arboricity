import LinearArboricity.Energy

/-! Energy contracts on the interior of a region. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

variable {h : V → ℝ} {w : V → V → ℝ} {X Y U : Finset V}

noncomputable def normSq (h : V → ℝ) (U : Finset V) (f : V → ℝ) :=
  ∑ x ∈ U, h x * (f x)^2

theorem Region.restrict (r : Region T U w a) (c : Chain T h) (hy : Y ⊆ U) :
    Region T Y w a := by
  refine ⟨fun _ h₁ _ h₂ => r.positive _ (hy h₁) _ (hy h₂),
    fun _ h₁ _ h₂ => r.inverse _ (hy h₁) _ (hy h₂),?_⟩
  intro x hx
  exact le_trans (sum_le_sum_of_subset_of_nonneg hy fun y hh _ =>
    mul_nonneg (c.nonneg x y) (r.positive _ (hy hx) y hh).le) (r.small x (hy hx))

theorem Region.contract (r : Region T Y w a) (c : Chain T h) (ha : 0 ≤ a)
    (hx : X ⊆ Y) (step : ∀ x ∈ X, ∀ y, T x y ≠ 0 → y ∈ Y) (f : V → ℝ) :
    normSq h X (act T f) ≤ a^2 * normSq h Y f := by
  apply le_trans (b := ∑ x ∈ X, a * ∑ y ∈ Y, h y * (f y)^2 * (T y x * w y x))
  · apply sum_le_sum
    intro x h'
    have hh : act T f x = ∑ y ∈ Y, T x y * f y := by
      exact (sum_subset (subset_univ Y) fun y _ hy =>
        by rw [show T x y = 0 from of_not_not fun h => hy (step x h' y h),zero_mul]).symm
    rw [hh]
    exact r.row c f (hx h')
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  unfold normSq
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  rw [← mul_sum,mul_comm a]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (c.pos _).le (sq_nonneg _))
  exact le_trans (sum_le_sum_of_subset_of_nonneg hx fun x hh _ =>
    mul_nonneg (c.nonneg y x) (r.positive _ hy x hh).le) (r.small y hy)

end LinearArboricity.Diffusion
