import LinearArboricity.ChoiceRates

/-! The two exponential-moment tolerances used for a round. -/

open Real

namespace LinearArboricity.Cycles.Nibble

variable {h d ε : ℝ} {k : ℕ}

noncomputable def degreeT (h : ℝ) := 1 / (10000 * h^4)

noncomputable def controlT (h : ℝ) (k : ℕ) := 1 / (1000000 * h^2 * k)

noncomputable def tolerance (h : ℝ) (k : ℕ) (b : ℝ) (m : ℝ) :=
  if b = 0 then h^2 / controlT h k else m / h^4

namespace Rates

theorem degree_t (a : Rates h d ε k) : 0 ≤ degreeT h ∧ degreeT h * 6 ≤ 1 := by
  have hp := a.hpos
  unfold degreeT
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  exact ⟨by positivity, by linarith only [one_le_pow₀ a.one (n := 4)]⟩

theorem control_t (a : Rates h d ε k) : 0 ≤ controlT h k ∧ controlT h k * 12 ≤ 1 := by
  have hp := a.hpos
  have hk := a.kpos
  have hu : 1 ≤ (k : ℝ) := ((one_le_pow₀ a.one).trans a.lower).trans a.dk
  unfold controlT
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  have he := one_le_mul_of_one_le_of_one_le (one_le_pow₀ a.one (n := 2)) hu
  exact ⟨by positivity, by linarith only [he]⟩

theorem degree_tail (a : Rates h d ε k) {N : ℝ} (hN : N ≤ 3 * (k : ℝ)^2) :
    h^2 + degreeT h ^ 2 * (N * mark h k * 6^2) ≤ degreeT h * (d / (2 * h^6)) := by
  have hp := a.hpos
  have hk := a.kpos
  have hm := mul_le_mul hN (mark_rate h k) a.mark_low (by positivity)
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 6^2)) (sq_nonneg _))) ?_
  unfold degreeT rate
  have hs : 10000000000 * h^12 ≤ d := by
    linarith only [mul_le_mul_of_nonneg_right a.large (pow_nonneg hp.le 12), a.lower]
  field_simp
  linarith only [a.kd, hs, a.dpos]

theorem control_tail (a : Rates h d ε k) {N b m : ℝ}
    (hN : N ≤ b * (3 * (k : ℝ)^2)) (hb : b ≤ 10 * m) (hm : 0 ≤ m)
    (hl : b ≠ 0 → h^10 * d ≤ m) :
    h^2 + controlT h k ^ 2 * (N * mark h k * 12^2) ≤ controlT h k * tolerance h k b m := by
  have hp := a.hpos
  have hk := a.kpos
  by_cases hz : b = 0
  · rw [tolerance, if_pos hz, mul_div_cancel₀ _ (by unfold controlT; positivity), add_le_iff_nonpos_right]
    have hn : N ≤ 0 := by simpa [hz] using hN
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hn a.mark_low) (sq_nonneg _))
  rw [tolerance, if_neg hz]
  have hu := hN.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have he := mul_le_mul hu (mark_rate h k) a.mark_low (by positivity)
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 12^2)) (sq_nonneg _))) ?_
  have h₁ : 10000000000 ≤ h^2 := by nlinarith only [a.large]
  have h₂ : 10000000000 * h^8 * k ≤ 2 * m := by
    have hc := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ h^8 * (k : ℝ))
    linarith only [hc, mul_le_mul_of_nonneg_left a.kd (by positivity : 0 ≤ h^10), hl hz]
  unfold controlT rate
  field_simp
  linarith only [hm, h₂]

end Rates
end LinearArboricity.Cycles.Nibble
