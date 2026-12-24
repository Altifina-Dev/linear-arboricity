import LinearArboricity.WaitingExposureStep
import LinearArboricity.WaitingTagMeasures

/-! Scale comparisons for the initial blocked budget. Here w stands for
ω and p can be any separation cost between one and √ω. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Waiting
open Scale

noncomputable def iota (w : ℝ) := (Real.log w) ^ (-(1 : ℝ) / 4)

structure Budget (d : ℕ) (w p : ℝ) : Prop where
  positive : 1 < w
  cap : w ≤ Real.log d
  cost : 1 ≤ p
  sep : p ≤ w ^ ((1 : ℝ) / 2)

variable {d : ℕ} {w p C : ℝ}

lemma Budget.positive_cost (h : Budget d w p) : 0 < p := zero_lt_one.trans_le h.cost

lemma Budget.positive_log (h : Budget d w p) : 0 < Real.log d :=
  zero_lt_one.trans (h.positive.trans_le h.cap)

lemma Budget.positive_iota (h : Budget d w p) : 0 < iota w :=
  Real.rpow_pos_of_pos (Real.log_pos h.positive) _

lemma Budget.bound (h : Budget d w p) (hc : C ≤ log d ^ ((1 : ℝ) / 4)) :
    C / log d ≤ iota w / p := by
  have hp := h.positive_cost
  have hl := h.positive_log
  have hw := zero_lt_one.trans h.positive
  have hu := Real.log_pos h.positive
  have hs : p ≤ log d ^ ((1 : ℝ) / 2) :=
    h.sep.trans (Real.rpow_le_rpow hw.le h.cap (by norm_num))
  have ht : log w ^ ((1 : ℝ) / 4) ≤ log d ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hu.le (by linarith only [Real.log_le_sub_one_of_pos hw, h.cap])
      (by norm_num)
  rw [iota, neg_div, Real.rpow_neg hu.le, ← one_div, div_div,
    div_le_div_iff₀ hl (by positivity), one_mul]
  refine le_trans (mul_le_mul hc (mul_le_mul ht hs hp.le (by positivity))
    (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add hl, ← Real.rpow_add hl,
    show (1 : ℝ)/4 + (1/4 + 1/2) = 1 by norm_num, Real.rpow_one]

lemma Budget.weak (h : Budget d w p) : iota w / p ≤ iota w := by
  rw [div_le_iff₀ h.positive_cost]
  exact le_mul_of_one_le_right h.positive_iota.le h.cost

lemma eventually_small (C : ℝ) : ∃ D : ℕ, ∀ d ≥ D, C ≤ log d ^ ((1 : ℝ)/4) := by
  let N := ⌈|C| ^ 4⌉₊
  obtain ⟨D, hD⟩ := eventually_growth N
  refine ⟨D, fun d hd => ?_⟩
  have hl := (hD d hd).log_degree
  have hp := zero_lt_one.trans hl
  have hh := (hD d hd).log_log
  unfold base at hh
  have hn : |C| ^ 4 ≤ log d :=
    (Nat.le_ceil _).trans (by linarith only [hh, Real.log_le_sub_one_of_pos hp])
  have he := Real.rpow_le_rpow (by positivity) hn (show (0 : ℝ) ≤ 1/4 by norm_num)
  rw [← Real.rpow_natCast_mul (abs_nonneg _), show ((4 : ℕ) : ℝ) * (1/4) = 1 by norm_num,
    Real.rpow_one] at he
  exact (le_abs_self C).trans he

end LinearArboricity.Waiting
