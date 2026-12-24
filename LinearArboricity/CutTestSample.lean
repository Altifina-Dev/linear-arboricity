import LinearArboricity.CutTestApprox
import LinearArboricity.CutTestBasic

/-! A short sequence approximating an arbitrary nonnegative column mixture. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

variable {U V : Type*} [Fintype U] [Fintype V] {W : U → V → ℝ} {r t : ℝ} {k : ℕ}

theorem Bounds.sample (b : Bounds W r t) {s : V → ℝ} (hs : ∀ v, 0 ≤ s v)
    (hk : 0 < k) (hm : ∑ v, s v ≤ k * √t) :
    ∃ f : Fin k → Option V, ∑ u, (vector W t f u - mixture W s u)^2 ≤ k * r^2 := by
  let p : Option V → ℝ := fun v ↦ match v with
    | none => 1 - (∑ w, s w) / (k * √t)
    | some w => s w / (k * √t)
  have ht := b.time
  have hp (v) : 0 ≤ p v := by
    cases v with
    | none => exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hm)
    | some v => exact div_nonneg (hs _) (by positivity)
  have hu : ∑ v, p v = 1 := by
    rw [Fintype.sum_option]
    simp only [p, div_eq_mul_inv, ← sum_mul]
    ring
  have he (u) : k * ∑ v, p v * column W t v u = mixture W s u := by
    rw [Fintype.sum_option]
    simp only [p, column, mul_zero, zero_add, mul_sum, mixture]
    refine sum_congr rfl fun v _ ↦ ?_
    field_simp
  obtain ⟨f, hf⟩ := finite_approx (column W t) p hp hu _ b.column_sq k
  simp only [he] at hf
  exact ⟨f, hf⟩

private theorem point_error {x y ξ r : ℝ} (hr : 0 < r) (hξ : |ξ| ≤ r) :
    |(phi x - phi y) * ξ| ≤ 1 / (8 * r^7) + 8 * r^9 * (x-y)^2 := by
  rw [abs_mul]
  refine le_trans (mul_le_mul (phi_lipschitz x y) hξ (abs_nonneg _) (by positivity)) ?_
  have h := sq_nonneg (1 - 8 * r^8 * |x-y|)
  have he : |x-y| ^ 2 = (x-y)^2 := sq_abs _
  rw [sub_sq, mul_pow, he] at h
  field_simp
  linarith only [h]

theorem Bounds.aggregate (b : Bounds W r t) {x y ξ : U → ℝ}
    (hξ : ∀ u, |ξ u| ≤ r)
    (hx : ((active x).card : ℝ) ≤ 2*r*k*√t) (hy : ((active y).card : ℝ) ≤ 2*r*k*√t)
    (he : ∑ u, (x u - y u)^2 ≤ k * r^2) :
    |(∑ u, phi (x u) * ξ u) - ∑ u, phi (y u) * ξ u| ≤ 1 / r^6 * k * √t := by
  have hr := b.pos
  let S := active x ∪ active y
  have hS : (S.card : ℝ) ≤ 4*r*k*√t := by
    have hu : (S.card : ℝ) ≤ (active x).card + ((active y).card : ℝ) := by
      exact_mod_cast card_union_le (active x) (active y)
    linarith only [hu, hx, hy]
  have hs : ∑ u ∈ S, (x u - y u)^2 ≤ k * r^2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _).trans he
  have hb : 16 * r^17 ≤ √t := by
    have h₄ : 16 ≤ r^4 := by
      exact le_trans (by norm_num : (16 : ℝ) ≤ 2^4)
        (pow_le_pow_left₀ (by norm_num) b.large _)
    refine le_trans (mul_le_mul_of_nonneg_right h₄ (by positivity)) ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ b.one (by decide : 4 + 17 ≤ 50)).trans b.root
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [← sum_subset (subset_univ S) (f := fun u ↦ (phi (x u) - phi (y u)) * ξ u)
    (fun u _ hu ↦ by
      have hx' : phi (x u) = 0 := by_contra fun h ↦ hu
        (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
      have hy' : phi (y u) = 0 := by_contra fun h ↦ hu
        (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
      simp only [hx', hy', sub_self, zero_mul])]
  refine le_trans (abs_sum_le_sum_abs _ _) ((sum_le_sum fun u _ ↦ point_error hr (hξ u)).trans ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hS (by positivity))
    (mul_le_mul_of_nonneg_left hs (by positivity))) ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k)]

end LinearArboricity.Cut
