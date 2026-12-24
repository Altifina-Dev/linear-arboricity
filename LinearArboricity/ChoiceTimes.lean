import LinearArboricity.ChoiceScale

/-!
# Numerical estimates for repeated matching rounds

Two times h² log h rounds suffice with label controls alone. There is no
initial loss of controlled path ends when restricting the ranks.
-/

open Real

namespace LinearArboricity.Cycles.Nibble

noncomputable def target (h d : ℝ) (j : ℕ) := d * exp (-2 * j / h^2)

noncomputable def slack (h : ℝ) (j : ℕ) := ((j : ℝ) + 1) / h^6

noncomputable def survival (h : ℝ) (j : ℕ) := exp (-(j : ℝ) / h^2)

theorem target_succ (h d : ℝ) (j : ℕ) :
    target h d (j + 1) = target h d j * exp (-2 / h^2) := by
  unfold target
  rw [mul_assoc, ← exp_add, Nat.cast_add, Nat.cast_one]
  congr 2
  ring

theorem slack_succ (h : ℝ) (j : ℕ) :
    slack h (j + 1) = slack h j + 1 / h^6 := by
  simp only [slack, Nat.cast_add, Nat.cast_one]
  ring

theorem survival_succ (h : ℝ) (j : ℕ) :
    survival h (j + 1) = survival h j * exp (-1 / h^2) := by
  unfold survival
  rw [← exp_add, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

theorem survival_le (h : ℝ) (j : ℕ) : survival h j ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) (sq_nonneg _))

structure Schedule (h d : ℝ) (s : ℕ) : Prop where
  lower : ∀ j ≤ s, h^13 ≤ target h d j
  upper : ∀ j ≤ s, target h d j ≤ exp h
  precision : ∀ j ≤ s, slack h j ≤ 1 / h^3
  total : 10 * survival h s + 42 * s / h^4 ≤ 2 / h

private theorem log_small {h : ℝ} (hh : 10000000000 ≤ h) : log h ≤ h / 1000 := by
  have hp : 0 < h := by linarith
  have h₁ := log_le_sub_one_of_pos (show 0 < h / 10000 by positivity)
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10000)
  rw [Real.log_div hp.ne' (by norm_num)] at h₁
  linarith

theorem schedule {h d : ℝ} (hh : 10000000000 ≤ h) (he : exp 1 ≤ h)
    (hd : h^20 ≤ d) (hd' : d ≤ exp h) : ∃ s, Schedule h d s := by
  have hp : 0 < h := by linarith
  have h₁ := (le_log_iff_exp_le hp).mpr he
  have h₀ : 0 < log h := by linarith
  let s := ⌈2 * h^2 * log h⌉₊
  have hs : 2 * h^2 * log h ≤ s := Nat.le_ceil _
  have hs' : (s : ℝ) < 2 * h^2 * log h + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu : (1 : ℝ) ≤ h^2 := by nlinarith
  have hm : (s : ℝ) ≤ 3 * h^2 * log h := by
    linarith only [hs', one_le_mul_of_one_le_of_one_le hu h₁]
  have hl : 100 * (s : ℝ) ≤ h^3 := by
    linarith only [hm, mul_le_mul_of_nonneg_left (log_small hh) (sq_nonneg h),
      pow_nonneg hp.le 3]
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hc : (j : ℝ) ≤ s := by exact_mod_cast hj
    have hb : 1 / h^7 ≤ exp (-2 * j / h^2) := by
      rw [one_div, ← exp_log (by positivity : 0 < h^7), ← exp_neg, exp_le_exp, log_pow]
      norm_num
      rw [le_div_iff₀ (by positivity)]
      linarith only [hc, hm, mul_nonneg (sq_nonneg h) h₀.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul hd hb (by positivity)
      (by exact (pow_nonneg hp.le _).trans hd))
    field_simp
  · intro j _
    refine le_trans (mul_le_of_le_one_right ((pow_nonneg hp.le _).trans hd) ?_) hd'
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))
  · intro j hj
    have hc : (j : ℝ) ≤ s := by exact_mod_cast hj
    have hv : h ≤ h^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ h) (by decide : 1 ≤ 3)
    have ht : (j : ℝ) + 1 ≤ h^3 := by linarith
    unfold slack
    exact (div_le_div_of_nonneg_right ht (by positivity)).trans_eq (by field_simp)
  · have hb : survival h s ≤ 1 / h^2 := by
      unfold survival
      rw [← Real.le_log_iff_exp_le (by positivity), one_div, Real.log_inv, log_pow]
      norm_num
      rw [div_le_iff₀ (by positivity)]
      linarith only [hs]
    have hz : 10 * (1 / h^2) + 42 * s / h^4 ≤ 2 / h := by
      field_simp
      linarith only [hl, mul_le_mul_of_nonneg_right hh (sq_nonneg h), sq_nonneg h]
    linarith only [hb, hz]

end LinearArboricity.Cycles.Nibble
