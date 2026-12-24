import LinearArboricity.CutTestFailure

/-! Independent row choices, including the Bernoulli sets in §11. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

open Sampling LocalLemma

variable {U V A : Type*} [Fintype U] [Fintype V] [Fintype A]
    {W : U → V → ℝ} {r t α : ℝ} {k : ℕ} {p : U → A → ℝ}
    {ξ : U → A → ℝ} {g : U → ℝ}

omit [Fintype A] in
theorem Bounds.independent_influences (b : Bounds W r t)
    (hξ : ∀ u a a', |ξ u a - ξ u a'| ≤ r^2) (hg : g ∈ vectors W t k) :
    Influences r t k g (fun x u ↦ ξ u (x u)) := by
  obtain ⟨hl, hs⟩ := b.vector_bounds hg
  have hr := b.pos
  refine ⟨fun u ↦ g u * r^2, ?_, ?_⟩
  · intro j _ x y h
    rw [← sum_sub_distrib, sum_eq_single j]
    · rw [← mul_sub, abs_mul, abs_of_nonneg (hl j).1]
      exact mul_le_mul_of_nonneg_left (hξ j _ _) (hl j).1
    · intro u _ hu
      simp only [h u hu, sub_self]
    · exact fun h ↦ False.elim (h (mem_univ _))
  · let S := univ.filter fun u ↦ g u ≠ 0
    have hu : 18 ≤ r^5 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) b.large _)
    calc
      _ = ∑ u ∈ S, (g u * r^2)^2 := by
        symm
        refine sum_subset (filter_subset _ _) fun u _ h ↦ ?_
        simp [S] at h
        simp [h]
      _ ≤ ∑ _u ∈ S, (3 * r^2)^2 := sum_le_sum fun u _ ↦
        pow_le_pow_left₀ (mul_nonneg (hl u).1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (hl u).2 (sq_nonneg _)) _
      _ ≤ 2*r*k*√t * (3 * r^2)^2 := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ r^5*k*√t by positivity)]

theorem Bounds.independent_rows (b : Bounds W r t)
    (hw : ∀ u a, 0 ≤ p u a) (hs : ∀ u, ∑ a, p u a = 1)
    (hz : ∀ u, mean (p u) (ξ u) = 0)
    (hξ : ∀ u a a', |ξ u a - ξ u a'| ≤ r^2) (m : ℕ) :
    mean (weight p) (fun x ↦ if Tests W r t m (fun u ↦ ξ u (x u)) then 0 else 1) ≤
      exp (-(√t/(2*r^22))) :=
  b.fails (ξ := fun x u ↦ ξ u (x u)) hw hs
    (fun u ↦ (mean_coordinate hs u (ξ u)).trans (hz u))
    (fun _ _ _ _ hg ↦ b.independent_influences hξ hg)

noncomputable def gain (α : ℝ) (a : Bool) : ℝ := (if a then 1/α else 0) - 1

omit [Fintype A] in
theorem Bounds.bernoulli (b : Bounds W r t) (ha : 0 < α) (ha' : α ≤ 1) (hl : 1/α ≤ r)
    (m : ℕ) :
    mean (weight (fun _ : U ↦ coin α))
      (fun x ↦ if Tests W r t m (fun u ↦ gain α (x u)) then 0 else 1) ≤
      exp (-(√t/(2*r^22))) := by
  refine b.independent_rows (ξ := fun _ ↦ gain α) (fun _ ↦ coin_pos ha.le ha')
    (fun _ ↦ coin_sum _) (fun _ ↦ ?_) (fun _ a a' ↦ ?_) _
  · simp [mean, coin, gain]
    field_simp
    ring
  · have hh := hl.trans (le_self_pow₀ b.one (by decide : 2 ≠ 0))
    have h := one_div_pos.mpr ha
    cases a <;> cases a' <;> simp only [gain, Bool.false_eq_true, if_false, if_true,
      abs_le] <;> constructor <;> linarith

end LinearArboricity.Cut
