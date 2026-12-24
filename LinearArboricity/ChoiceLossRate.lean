import LinearArboricity.ChoiceRates

/-! Marginal probabilities for loss and for a surviving degree. -/

open Real

namespace LinearArboricity.Cycles.Nibble.Rates

variable {h d ε : ℝ} {k : ℕ}

theorem lost_bound (a : Rates h d ε k) {b : ℝ} (hb : (1 - ε) * d ≤ b) :
    1 - exp (-1/h^2) - b * (rate h k * exp (-3/h^2)) ≤ 4 / h^4 := by
  have hp := a.hpos
  have hk := a.kpos
  have he : 3 ≤ h^2 := by nlinarith only [a.large]
  have h₁ : 0 ≤ 1 - 3/h^2 := sub_nonneg.mpr (by rw [div_le_one (by positivity)]; exact he)
  have h₂ : 1 - 3/h^2 ≤ exp (-3/h^2) := by
    rw [neg_div]
    linarith only [Real.add_one_le_exp (-(3/h^2))]
  have he' : 3 ≤ h^3 := by
    have hu := pow_le_pow_right₀ a.one (by decide : 2 ≤ 3)
    exact he.trans hu
  have hl : 0 ≤ (1 - 3/h^3) * (k : ℝ) :=
    mul_nonneg (sub_nonneg.mpr (by rw [div_le_one (by positivity)]; exact he')) hk.le
  have hg := mul_le_mul (a.controlled.trans hb) h₂ h₁ (hl.trans (a.controlled.trans hb))
  have hs : (1 - 3/h^3) * (k : ℝ) * (1 - 3/h^2) * rate h k ≥ 1/h^2 - 4/h^4 := by
    unfold rate
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (by linarith only [a.large] : 3 ≤ h) (sq_nonneg h)]
  have hu : 1 - exp (-1/h^2) ≤ 1/h^2 := by
    rw [neg_div]
    linarith only [Real.add_one_le_exp (-(1/h^2))]
  linarith only [hs, hu, mul_le_mul_of_nonneg_right hg a.rate_pos.le]

theorem decay_low (a : Rates h d ε k) : 3 / 4 ≤ decay h := by
  have hp := a.hpos
  have he : 2/h^2 ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [a.large]
  unfold decay
  rw [neg_div]
  linarith only [Real.add_one_le_exp (-(2/h^2)), he]

theorem remaining (a : Rates h d ε k) {n : ℕ} (hn : n ≤ 2*k) (hn' : 2*k ≤ n + 2) :
    decay h ≤ (1 - mark h k)^n ∧ (1 - mark h k)^n ≤ decay h + 2 * rate h k := by
  have hp := a.hpos
  have hk := a.kpos
  have hn₁ : (n : ℝ) ≤ 2 * k := by exact_mod_cast hn
  have hn₂ : 2 * (k : ℝ) ≤ n + 2 := by exact_mod_cast hn'
  have he : 2/h^2 = (2 * k) * rate h k := by unfold rate; field_simp
  have hl : -2/h^2 ≤ -(n : ℝ) * rate h k := by
    rw [neg_div]
    linarith only [he, mul_le_mul_of_nonneg_right hn₁ a.rate_pos.le]
  have hu : -(n : ℝ) * rate h k - (-2/h^2) ≤ 2 * rate h k := by
    rw [neg_div]
    linarith only [he, mul_le_mul_of_nonneg_right hn₂ a.rate_pos.le]
  let b := -(n : ℝ) * rate h k
  have hb : b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) a.rate_pos.le
  have hs := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2/h^2 - b)) (exp_pos b).le
  rw [← exp_add, sub_add_cancel] at hs
  have hh : (b - -2/h^2) * exp b ≤ 2 * rate h k :=
    (mul_le_of_le_one_right (sub_nonneg.mpr hl) (Real.exp_le_one_iff.mpr hb)).trans hu
  rw [probability]
  refine ⟨exp_le_exp.mpr hl, ?_⟩
  change exp b ≤ exp (-2/h^2) + _
  linarith only [hh, hs]

theorem room (a : Rates h d ε k) :
    2 * rate h k * k + d / (2 * h^6) ≤ (1 / h^6) * (d * decay h) := by
  have hp := a.hpos
  have hk := a.kpos
  have hb : 8 * h^4 ≤ d := by
    have he := (pow_le_pow_right₀ a.one (by decide : 5 ≤ 13)).trans a.lower
    linarith only [he, mul_le_mul_of_nonneg_right (by linarith only [a.large] : 8 ≤ h)
      (by positivity : 0 ≤ h^4)]
  unfold rate
  field_simp
  linarith only [hb, mul_le_mul_of_nonneg_left a.decay_low a.dpos.le]

end LinearArboricity.Cycles.Nibble.Rates
