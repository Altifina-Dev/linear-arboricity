import LinearArboricity.SamplingScale

/-! Uniform numerical thresholds in the application of Lemma 6.1. -/

open Real

namespace LinearArboricity.Cycles

structure ChoiceScale (H τ κ : ℝ) (b k : ℕ) (h μ : ℝ) : Prop where
  size : 32 ≤ b
  tail : 8 * log b ≤ τ^2 * (τ / 100 * (log b)^200) / 1000000
  levels : b^2 < 2^k
  large : H ≤ h
  precision : 0 < h
  positive : 0 < μ
  lower : h^50 ≤ μ
  upper : μ ≤ exp h
  weight : 2 * μ ≤ (log b)^200
  degree : (b : ℝ)^2 ≤ exp h
  occurs : 2 * (b : ℝ)^2 * k ≤ exp h
  spare : k * (4 / (κ * h)) ≤ 1 / 64

private theorem log_two_half : 1 / 2 ≤ log 2 := by
  have ht := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at ht
  linarith

theorem choice_scale {H τ κ : ℝ} (ht : 0 < τ) (hp : 0 < κ) :
    ∃ B : ℕ, ∀ b ≥ B, ∃ k : ℕ, ∃ h μ : ℝ, ChoiceScale H τ κ b k h μ := by
  obtain ⟨B, hB⟩ := exists_nat_gt
    (exp (max (max H 100) (max (800000000 / τ^3) (1792 / κ))))
  refine ⟨max B 32, fun b hb ↦ ?_⟩
  obtain ⟨hB', hb'⟩ := max_le_iff.mp hb
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have he := (lt_log_iff_exp_lt hb₀).mpr (hB.trans_le (by exact_mod_cast hB'))
  obtain ⟨⟨hH, h₁⟩, h₂, h₃⟩ := (max_lt_iff.mp he).imp max_lt_iff.mp max_lt_iff.mp
  let t := log b
  let k := ⌈6 * t⌉₊
  have ht₀ : 0 < t := by unfold t; linarith
  have ht₁ : 1 ≤ t := by unfold t; linarith
  have ht₂ : 100 ≤ t := h₁.le
  have hk : 6 * t ≤ k := Nat.le_ceil _
  have hk' : (k : ℝ) ≤ 7 * t := by
    have hg : (k : ℝ) < 6 * t + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hs : t ≤ t^2 := by nlinarith
  have h4 : (b : ℝ)^4 ≤ exp (t^2) := by
    rw [← log_le_iff_le_exp (by positivity), log_pow]
    change ((4 : ℕ) : ℝ) * t ≤ t^2
    norm_num
    nlinarith
  refine ⟨k, t^2, t^100, hb', ?_, ?_, hH.le.trans hs, by positivity, by positivity,
    by rw [← pow_mul], ?_, ?_, ?_, ?_, ?_⟩
  · have hg : 800000000 ≤ t * τ^3 := (div_lt_iff₀ (by positivity)).mp h₂ |>.le
    have ht' := pow_le_pow_right₀ ht₁ (by decide : 2 ≤ 200)
    change 8 * t ≤ τ^2 * (τ / 100 * t^200) / 1000000
    linarith only [mul_le_mul_of_nonneg_right hg ht₀.le,
      mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ τ^3)]
  · have hg : (b : ℝ)^2 < (2 : ℝ)^k := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), log_pow, log_pow]
      change ((2 : ℕ) : ℝ) * t < (k : ℝ) * log 2
      norm_num
      linarith only [mul_le_mul hk log_two_half (by norm_num) (Nat.cast_nonneg _), ht₀]
    exact_mod_cast hg
  · rw [← log_le_iff_le_exp (by positivity), log_pow]
    norm_num
    nlinarith [log_le_sub_one_of_pos ht₀]
  · have hu : t ≤ t^100 := by
      simpa only [pow_one] using pow_le_pow_right₀ ht₁ (by decide : 1 ≤ 100)
    change 2 * t^100 ≤ t^200
    rw [show (200 : ℕ) = 100 + 100 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith : 2 ≤ t^100) (by positivity)
  · have hd : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    exact (pow_le_pow_right₀ hd (by decide : 2 ≤ 4)).trans h4
  · have hd : (32 : ℝ) ≤ b := by exact_mod_cast hb'
    have hlog : t ≤ (b : ℝ) - 1 := log_le_sub_one_of_pos hb₀
    have hg : 2 * (k : ℝ) ≤ (b : ℝ)^2 := by nlinarith
    refine le_trans ?_ h4
    linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg (b : ℝ))]
  · have hg : 1792 ≤ t * κ := (div_lt_iff₀ hp).mp h₃ |>.le
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hg ht₀.le, hk']

end LinearArboricity.Cycles
