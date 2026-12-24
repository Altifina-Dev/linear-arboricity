import LinearArboricity.CutTestCondition

/-! Cut tests for uniform sets of fixed size, including a rescaling of the masses. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

open Sampling LocalLemma

variable {U V A : Type*} [Fintype U] [Fintype V] [Fintype A]
    {W : U → V → ℝ} {r t α β : ℝ} {m n : ℕ}

theorem Bounds.restrict (b : Bounds W r t) (e : A ↪ U) :
    Bounds (fun a ↦ W (e a)) r t := by
  refine ⟨b.large, b.size, b.columns, fun _ ↦ b.nonneg _, fun _ ↦ b.entries _, fun v ↦ ?_⟩
  have he : (∑ a, W (e a) v) = ∑ u ∈ univ.image e, W u v := by
    rw [sum_image e.injective.injOn]
  rw [he]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun u _ _ ↦ b.nonneg _ _)) (b.sums _)

omit [Fintype A] in
theorem Bounds.bernoulli_scale (b : Bounds W r t) (ha : 0 < α) (ha' : α ≤ 1) (hb : 0 < β)
    (hl : β/α ≤ r) (m : ℕ) :
    mean (weight (fun _ : U ↦ coin α))
      (fun x ↦ if Tests W r t m (fun u ↦ β * gain α (x u)) then 0 else 1) ≤
      exp (-(√t/(2*r^22))) := by
  refine b.independent_rows (ξ := fun _ a ↦ β * gain α a) (fun _ ↦ coin_pos ha.le ha')
    (fun _ ↦ coin_sum _) (fun _ ↦ ?_) (fun _ a a' ↦ ?_) _
  · rw [mul_mean]
    have hu : mean (coin α) (gain α) = 0 := by
      simp [mean, coin, gain]
      field_simp
      ring
    rw [hu, mul_zero]
  · have hh := hl.trans (le_self_pow₀ b.one (by decide : 2 ≠ 0))
    have h := div_pos hb ha
    rw [← mul_one_div] at hh h
    cases a <;> cases a' <;> simp only [gain, Bool.false_eq_true, if_false, if_true,
      abs_le] <;> constructor <;> linarith

omit [Fintype A] in
theorem Bounds.fixed_size (b : Bounds W r t) (hu : (Fintype.card U : ℝ) ≤ exp r)
    (ha : 0 < α) (ha' : α ≤ 1) (hb : 0 < β) (hl : β/α ≤ r)
    (hm : α * Fintype.card U = n) (hn : n ≤ Fintype.card U) (m : ℕ) :
    (∑ S ∈ powersetCard n (univ : Finset U),
      if Tests W r t m (fun u ↦ β * gain α (bits S u)) then 0 else 1 : ℝ) ≤
      ((Fintype.card U).choose n : ℝ) * exp (-r) := by
  have he : (Fintype.card U + 1:ℝ) * exp (-(√t/(2*r^22))) ≤ exp (-r) := by
    have hu' : (Fintype.card U + 1:ℝ) ≤ exp (r + 1) := by
      rw [exp_add]
      nlinarith only [hu, b.large, Real.add_one_le_exp r, Real.add_one_le_exp 1]
    refine le_trans (mul_le_mul_of_nonneg_right hu' (exp_pos _).le) ?_
    rw [← exp_add, exp_le_exp, mul_comm 2 (r^22), ← div_div]
    linarith only [b.room]
  refine le_trans (condition_size ha.le ha' hm hn _ (fun x ↦ ?_)
    (b.bernoulli_scale ha ha' hb hl m)) (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  split <;> norm_num

end LinearArboricity.Cut
