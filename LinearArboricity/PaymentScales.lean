import LinearArboricity.PaymentRate

/-! Payment rates and the stronger exposure budget for the stage
about to begin. All estimates are uniform over prefixes. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Payment

open Waiting (iota)

variable {d n i : ℕ} {w K : ℝ}

structure Scales (d : ℕ) (w K : ℝ) : Prop where
  positive : 1 < w
  degree : w ≤ log d
  constant : 1 ≤ K
  threshold : 10^9 * K ≤ log w ^ ((1:ℝ)/4)

lemma large_scales (K : ℝ) (hk : 1 ≤ K) :
    ∃ W : ℝ, ∀ w ≥ W, ∀ d : ℕ, w ≤ log d → Scales d w K := by
  refine ⟨exp ((10^9*K)^4), fun w hw d hd => ⟨?_,hd,hk,?_⟩⟩
  · have hh : 0 < K := zero_lt_one.trans_le hk
    exact (Real.one_lt_exp_iff.mpr (by positivity)).trans_le hw
  · have he := Real.log_le_log (Real.exp_pos _) hw
    rw [Real.log_exp] at he
    have hh : 0 < K := zero_lt_one.trans_le hk
    have ht := Real.rpow_le_rpow (by positivity) he (by norm_num : 0 ≤ (1:ℝ)/4)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 10^9 * K),
      show ((4:ℕ):ℝ) * (1/4) = 1 by norm_num,Real.rpow_one] at ht
    exact ht

namespace Scales

variable (h : Scales d w K)
include h

lemma pos : 0 < K := zero_lt_one.trans_le h.constant
lemma logpos : 0 < log w := Real.log_pos h.positive
lemma base (i : ℕ) : Waiting.Budget d w (sep w i) := budget h.positive h.degree i
lemma iota_pos : 0 < iota w := (h.base 0).positive_iota

lemma one : 1 ≤ log w := by
  have hh : 1 ≤ log w ^ ((1:ℝ)/4) := by linarith only [h.constant,h.threshold]
  by_contra! hlt
  exact hh.not_gt (Real.rpow_lt_one h.logpos.le hlt (by norm_num))

lemma iota_bound : iota w ≤ 1 / 1000 := by
  rw [Waiting.iota, neg_div, Real.rpow_neg h.logpos.le, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h.constant,h.threshold])

lemma budget_bound : 8192 * K * (548 / log w) ≤ iota w / 8 := by
  have hp := h.logpos
  have ht := Real.rpow_pos_of_pos hp ((1:ℝ)/4)
  have he : log w ^ ((1:ℝ)/4) * log w ^ ((1:ℝ)/4) ≤ log w := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_self_of_one_le h.one (by norm_num)
  rw [Waiting.iota,neg_div,Real.rpow_neg hp.le,← one_div,div_div,
    ← mul_div_assoc,div_le_div_iff₀ hp (by positivity),one_mul]
  linarith only [he,mul_le_mul_of_nonneg_right h.threshold ht.le,mul_nonneg h.pos.le ht.le]

lemma sharp (hi : (i:ℝ) ≤ 4 * log d) :
    8192 * K * ∑ j ∈ range i, fee d w j ≤ iota w / (8 * sep w i) := by
  have hs := (h.base i).positive_cost
  have hh := (mul_le_mul_of_nonneg_left (cumulative h.positive h.degree hi)
    (mul_nonneg (by norm_num) h.pos.le)).trans h.budget_bound
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh]

lemma total (hi : (i:ℝ) ≤ 4 * log d) :
    8192 * K * ∑ j ∈ range i, fee d w j ≤ iota w / 8 :=
  (h.sharp hi).trans (div_le_div_of_nonneg_left h.iota_pos.le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (h.base i).cost))

lemma current (hi : ((i+1:ℕ):ℝ) ≤ 4 * log d) : 8192 * (K * fee d w i) ≤ iota w / 8 := by
  have he := h.total hi
  rw [sum_range_succ] at he
  have hp := h.pos
  have hh : 0 ≤ ∑ j ∈ range i, fee d w j :=
    sum_nonneg fun j _ => (fee_pos h.positive h.degree j).le
  linarith only [he,mul_nonneg hp.le hh]

lemma small (hi : ((i+1:ℕ):ℝ) ≤ 4 * log d) : K * fee d w i ≤ 1 / 100000 := by
  linarith only [h.current hi,h.iota_bound]

lemma transfer {A : ℝ} (ha : 8*A ≤ log d ^ ((1:ℝ)/4)) (i : ℕ) :
    A / log d ≤ iota w / (8 * sep w i) := by
  have he := (h.base i).bound ha
  have hp := (h.base i).positive_log
  have hs := (h.base i).positive_cost
  rw [div_le_div_iff₀ hp hs] at he
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith only [he]

end Scales
end LinearArboricity.Payment
