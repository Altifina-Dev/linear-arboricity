import LinearArboricity.CutTransferRankThin

/-!
Extra precision in the rank restriction gives a budget of m/h for
uncovered vertices in the final matching and m/h for the extreme ranks.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

variable {h μ : ℝ} {r : ℕ}

structure Scale (h μ : ℝ) (r : ℕ) : Prop where
  large : 2000000 ≤ h
  lower : h^50 ≤ μ
  upper : μ ≤ exp h
  ranks : h^11 ≤ r
  ranks' : (r:ℝ) ≤ 2*h^11

lemma scale_exists (hh : 2000000 ≤ h) (hm : h^50 ≤ μ) (he : μ ≤ exp h) :
    ∃ r, Scale h μ r := by
  have hp : 1 ≤ h := by linarith
  refine ⟨⌈h^11⌉₊,hh,hm,he,Nat.le_ceil _,?_⟩
  have hh' := one_le_pow₀ hp (n := 11)
  linarith only [Nat.ceil_lt_add_one ((by norm_num : (0:ℝ) ≤ 1).trans hh'),hh']

namespace Scale

variable (s : Scale h μ r)
include s

lemma one : 1 ≤ h := by linarith only [s.large]
lemma pos : 0 < h := zero_lt_one.trans_le s.one
lemma mpos : 0 < μ := (pow_pos s.pos _).trans_le s.lower
lemma rpos : 0 < (r:ℝ) := (pow_pos s.pos _).trans_le s.ranks
lemma room : 100 ≤ h := by linarith only [s.large]

lemma initial : (2*h)^20 ≤ μ / (2 * r) := by
  rw [le_div_iff₀ (mul_pos (by norm_num) s.rpos)]
  have he := (pow_le_pow_right₀ s.one (by decide : 33 ≤ 50)).trans s.lower
  have ht : 5000000 ≤ h^2 := by nlinarith only [s.large]
  linarith only [he,mul_le_mul_of_nonneg_left s.ranks' (pow_nonneg s.pos.le 20),
    mul_le_mul_of_nonneg_right ht (pow_nonneg s.pos.le 31),pow_nonneg s.pos.le 31]

lemma controls : (2*h)^10 * (μ / (2 * r)) ≤ μ := by
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos (by norm_num) s.rpos)]
  linarith only [mul_le_mul_of_nonneg_right s.ranks s.mpos.le,
    mul_le_mul_of_nonneg_right s.large (mul_nonneg (pow_nonneg s.pos.le 10) s.mpos.le),
    mul_nonneg (pow_nonneg s.pos.le 10) s.mpos.le]

lemma rsmall : (r:ℝ) ≤ exp h := by
  have he := (pow_le_pow_right₀ s.one (by decide : 12 ≤ 50)).trans s.lower
  linarith only [s.ranks',s.upper,he,
    mul_le_mul_of_nonneg_right (by linarith only [s.large] : 2 ≤ h) (pow_nonneg s.pos.le 11)]

lemma doubled : μ + 2*(μ/h^8) ≤ 2 * μ := by
  have hh : 2 ≤ h^8 := (by linarith only [s.large] : 2 ≤ h).trans (le_self_pow₀ s.one (by decide))
  have he := div_le_div_of_nonneg_left s.mpos.le (by norm_num) hh
  linarith only [he]

lemma deviation :
    h^2 + (1 / h^20)^2 * (4 * μ * 4^2) ≤ 1 / h^20 * (μ / h^18) := by
  have hp := s.pos
  have he := (pow_le_pow_right₀ s.one (by decide : 42 ≤ 50)).trans s.lower
  have hf : 65 ≤ h^2 := by nlinarith only [s.large]
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_right hf s.mpos.le]

lemma margin :
    2*(μ / h^8) + μ / r + 2 * r * (μ / h^18) ≤ μ / (2*h)^6 := by
  have hp := s.pos
  have hr := s.rpos
  have h₁ : μ / r ≤ μ / h^8 := div_le_div_of_nonneg_left s.mpos.le (by positivity)
    ((pow_le_pow_right₀ s.one (by decide : 8 ≤ 11)).trans s.ranks)
  have h₂ : 2 * r * (μ / h^18) ≤ 4 * (μ / h^7) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right s.ranks' s.mpos.le]
  have h₃ : 7 * (μ / h^7) ≤ μ / (2*h)^6 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (by linarith only [s.large] : 448 ≤ h) s.mpos.le]
  have h₄ : μ/h^8 ≤ μ/h^7 := div_le_div_of_nonneg_left s.mpos.le (by positivity)
    (pow_le_pow_right₀ s.one (by decide))
  linarith only [h₁,h₂,h₃,h₄]

lemma low {a b : ℝ} (ha : μ - 2*(μ / h^8) ≤ a)
    (hb : a * ((1 - 1 / r) / (2 * r)) - μ / h^18 ≤ b) :
    (1 - 1 / (2*h)^6) * (μ / (2 * r)) ≤ b := by
  have hr := s.rpos
  have hp := s.pos
  have hn : 0 ≤ 1 - 1 / (r : ℝ) := sub_nonneg.mpr
    ((div_le_one hr).mpr ((one_le_pow₀ s.one).trans s.ranks))
  have hk := mul_le_mul_of_nonneg_right ha hn
  rw [sub_le_iff_le_add, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hb
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hm := s.margin
  have hu : 0 ≤ μ / h^8 / r := div_nonneg
    (div_nonneg s.mpos.le (by positivity)) hr.le
  simp only [div_eq_mul_inv] at hk hb hm hu ⊢
  linarith only [hk,hb,hm,hu]

lemma high {a b : ℝ} (ha : a ≤ μ + 2*(μ / h^8))
    (hb : b ≤ a * (1 / (2 * (r : ℝ))) + μ / h^18) :
    b ≤ (1 + 1 / (2*h)^6) * (μ / (2 * r)) := by
  have hr := s.rpos
  rw [← sub_le_iff_le_add, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hb
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hm := s.margin
  have hk := div_nonneg s.mpos.le hr.le
  simp only [div_eq_mul_inv] at ha hb hm hk ⊢
  linarith only [ha,hb,hm,hk]

end Scale
end LinearArboricity.Cycles.StageRanks
