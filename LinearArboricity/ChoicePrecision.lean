import LinearArboricity.ChoiceScale

/-! Quantitative estimates for the initial ranks in §6.2. -/

open Real

namespace LinearArboricity.Cycles.Ranks

variable {h μ : ℝ} {r : ℕ}

structure Size (h μ : ℝ) (r : ℕ) : Prop where
  large : 100 ≤ h
  lower : h^50 ≤ μ
  upper : μ ≤ exp h
  ranks : h^10 ≤ (r : ℝ)
  ranks' : (r : ℝ) ≤ 2 * h^10

theorem size_exists (hh : 100 ≤ h) (hm : h^50 ≤ μ) (he : μ ≤ exp h) :
    ∃ r, Size h μ r := by
  refine ⟨⌈h^10⌉₊, hh, hm, he, Nat.le_ceil _, ?_⟩
  have hp : 1 ≤ h := by linarith
  have ha : 1 ≤ h^10 := one_le_pow₀ hp
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ h^10)]

namespace Size

theorem pos (s : Size h μ r) : 0 < h := by linarith only [s.large]

theorem one (s : Size h μ r) : 1 ≤ h := by linarith only [s.large]

theorem mass_pos (s : Size h μ r) : 0 < μ := (pow_pos s.pos _).trans_le s.lower

theorem rpos (s : Size h μ r) : 0 < (r : ℝ) := (pow_pos s.pos _).trans_le s.ranks

theorem initial (s : Size h μ r) : h^20 ≤ μ / (2 * r) := by
  rw [le_div_iff₀ (mul_pos (by norm_num) s.rpos)]
  have he := (pow_le_pow_right₀ s.one (by decide : 31 ≤ 50)).trans s.lower
  linarith only [he, mul_le_mul_of_nonneg_left s.ranks' (pow_nonneg s.pos.le 20),
    mul_le_mul_of_nonneg_right (by linarith only [s.large] : 4 ≤ h) (pow_nonneg s.pos.le 30)]

theorem controls (s : Size h μ r) : h^10 * (μ / (2 * r)) ≤ μ := by
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos (by norm_num) s.rpos)]
  linarith only [mul_le_mul_of_nonneg_right s.ranks s.mass_pos.le,
    mul_pos s.mass_pos s.rpos]

theorem rsmall (s : Size h μ r) : (r : ℝ) ≤ exp h := by
  have he := (pow_le_pow_right₀ s.one (by decide : 11 ≤ 50)).trans s.lower
  linarith only [s.ranks', s.upper, he,
    mul_le_mul_of_nonneg_right (by linarith only [s.large] : 2 ≤ h) (pow_nonneg s.pos.le 10)]

theorem doubled (s : Size h μ r) : μ + μ / h^8 ≤ 2 * μ := by
  have he : μ / h^8 ≤ μ := div_le_self s.mass_pos.le (one_le_pow₀ s.one)
  linarith only [he]

theorem deviation (s : Size h μ r) :
    h^2 + (1 / h^20)^2 * (4 * μ * 4^2) ≤ 1 / h^20 * (μ / h^18) := by
  have hp := s.pos
  have he := (pow_le_pow_right₀ s.one (by decide : 42 ≤ 50)).trans s.lower
  have hf : 65 ≤ h^2 := by nlinarith only [s.large]
  field_simp
  linarith only [he, mul_le_mul_of_nonneg_right hf s.mass_pos.le]

private theorem margin (s : Size h μ r) :
    μ / h^8 + μ / r + 2 * r * (μ / h^18) ≤ μ / h^6 := by
  have hp := s.pos
  have hr := s.rpos
  have h₁ : μ / r ≤ μ / h^8 := div_le_div_of_nonneg_left s.mass_pos.le (by positivity)
    ((pow_le_pow_right₀ s.one (by decide : 8 ≤ 10)).trans s.ranks)
  have h₂ : 2 * r * (μ / h^18) ≤ 4 * (μ / h^8) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right s.ranks' s.mass_pos.le]
  have h₃ : 6 * (μ / h^8) ≤ μ / h^6 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right
      (by nlinarith only [s.large] : 6 ≤ h^2) s.mass_pos.le]
  linarith only [h₁, h₂, h₃]

theorem label_lower (s : Size h μ r) {a b : ℝ} (ha : μ - μ / h^8 ≤ a)
    (hb : |b - a * ((1 - 1 / r) / (2 * r))| ≤ μ / h^18) :
    (1 - 1 / h^6) * (μ / (2 * r)) ≤ b := by
  have hr := s.rpos
  have hp := s.pos
  have hn : 0 ≤ 1 - 1 / (r : ℝ) := sub_nonneg.mpr
    ((div_le_one hr).mpr ((one_le_pow₀ s.one).trans s.ranks))
  have hk := mul_le_mul_of_nonneg_right ha hn
  have hc := (abs_le.mp hb).1
  rw [neg_le_sub_iff_le_add, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hc
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hm := s.margin
  have hu : 0 ≤ μ / h^8 / r := div_nonneg
    (div_nonneg s.mass_pos.le (by positivity)) hr.le
  simp only [div_eq_mul_inv] at hk hc hm hu ⊢
  linarith only [hk, hc, hm, hu]

theorem high (s : Size h μ r) {a b : ℝ} (ha : a ≤ μ + μ / h^8)
    (hb : b ≤ a * (1 / (2 * (r : ℝ))) + μ / h^18) :
    b ≤ (1 + 1 / h^6) * (μ / (2 * r)) := by
  have hr := s.rpos
  rw [← sub_le_iff_le_add, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hb
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hm := s.margin
  have hk := div_nonneg s.mass_pos.le hr.le
  simp only [div_eq_mul_inv] at ha hb hm hk ⊢
  linarith only [ha, hb, hm, hk]

end Size
end LinearArboricity.Cycles.Ranks
