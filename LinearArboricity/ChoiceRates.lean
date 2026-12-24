import LinearArboricity.ChoiceScale

/-! Parameters and one-vertex probability estimates for a matching round. -/

open Real

namespace LinearArboricity.Cycles.Nibble

variable {h d ε : ℝ} {k : ℕ}

noncomputable def rate (h : ℝ) (k : ℕ) := 1 / (h^2 * k)
noncomputable def mark (h : ℝ) (k : ℕ) := 1 - exp (-rate h k)
noncomputable def decay (h : ℝ) := exp (-2 / h^2)

structure Rates (h d ε : ℝ) (k : ℕ) : Prop where
  large : 10000000000 ≤ h
  lower : h^13 ≤ d
  upper : d ≤ exp h
  pos : 0 ≤ ε
  precision : ε ≤ 1 / h^3
  round_up : (1 + ε) * d ≤ k
  round_down : (k : ℝ) ≤ (1 + ε) * d + 1

namespace Rates

theorem hpos (a : Rates h d ε k) : 0 < h := by linarith only [a.large]
theorem one (a : Rates h d ε k) : 1 ≤ h := by linarith only [a.large]
theorem dpos (a : Rates h d ε k) : 0 < d := (pow_pos a.hpos _).trans_le a.lower
theorem dk (a : Rates h d ε k) : d ≤ k :=
  (le_mul_of_one_le_left a.dpos.le (le_add_of_nonneg_right a.pos)).trans a.round_up
theorem kpos (a : Rates h d ε k) : 0 < (k : ℝ) := a.dpos.trans_le a.dk

theorem tiny (a : Rates h d ε k) : 1 ≤ d * (1 / h^3) := by
  have hp := a.hpos
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
  exact (pow_le_pow_right₀ a.one (by decide : 3 ≤ 13)).trans a.lower

theorem controlled (a : Rates h d ε k) : (1 - 3 / h^3) * (k : ℝ) ≤ (1 - ε) * d := by
  have he := mul_le_mul_of_nonneg_right a.precision a.dpos.le
  have hf := mul_le_mul_of_nonneg_left a.dk (show 0 ≤ 1 / h^3 by have := a.hpos; positivity)
  have ht := a.tiny
  simp only [div_eq_mul_inv] at he hf ht ⊢
  linarith only [a.round_down, he, hf, ht]

theorem kd (a : Rates h d ε k) : (k : ℝ) ≤ 2 * d := by
  have hp := a.hpos
  have hl : h ≤ h^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ a.one (by decide : 1 ≤ 3)
  have hu : 1 / h^3 ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hl, a.large]
  linarith only [a.round_down, a.tiny, mul_le_mul_of_nonneg_right a.precision a.dpos.le,
    mul_le_mul_of_nonneg_right hu a.dpos.le]

theorem rate_pos (a : Rates h d ε k) : 0 < rate h k := by
  have := a.hpos
  have := a.kpos
  unfold rate
  positivity

theorem mark_low (a : Rates h d ε k) : 0 ≤ mark h k :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr a.rate_pos.le))

theorem mark_high (h : ℝ) (k : ℕ) : mark h k ≤ 1 := sub_le_self _ (exp_pos _).le

theorem mark_rate (h : ℝ) (k : ℕ) : mark h k ≤ rate h k := by
  unfold mark
  linarith only [Real.add_one_le_exp (-rate h k)]

theorem probability (h : ℝ) (k n : ℕ) :
    (1 - mark h k)^n = exp (-(n : ℝ) * rate h k) := by
  rw [mark, sub_sub_cancel, ← Real.exp_nat_mul]
  congr 1
  ring

theorem no_trial (a : Rates h d ε k) : (1 - mark h k)^k = exp (-1/h^2) := by
  have hp := a.hpos
  have hk := a.kpos
  rw [probability, rate]
  congr 1
  field_simp

theorem isolate (a : Rates h d ε k) {n : ℕ} (hn : 0 < n) (hu : n ≤ 3*k) :
    rate h k * exp (-3/h^2) ≤ mark h k * (1 - mark h k)^(n-1) := by
  have hp := a.hpos
  have hk := a.kpos
  have hr := a.rate_pos
  have ht : rate h k * exp (-rate h k) ≤ mark h k := by
    rw [mark, le_sub_iff_add_le, ← add_one_mul, exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (exp_pos _), one_mul]
    exact Real.add_one_le_exp _
  rw [probability]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
  rw [mul_assoc, ← exp_add, Nat.cast_sub hn, Nat.cast_one]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hr.le
  have hu' : (n : ℝ) ≤ 3 * k := by exact_mod_cast hu
  unfold rate
  field_simp
  linarith only [hu']

end Rates
end LinearArboricity.Cycles.Nibble
