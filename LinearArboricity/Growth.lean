import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Scale separation in §8.2, including the two integer roundings.
We use domination by arbitrary fixed natural powers. -/

open Real Filter

namespace LinearArboricity.Scale

noncomputable section

def base (d : ℕ) := log (log d)
def E (j d : ℕ) := exp (base d ^ j)
def L2 (d : ℕ) := E 2 d
def L3 (d : ℕ) : ℝ := ⌈E 3 d⌉₊
def L4 (d : ℕ) : ℝ := ⌈E 4 d⌉₊
def tau (d : ℕ) := 1 / L3 d ^ 8

structure Growth (N d : ℕ) : Prop where
  degree : (1 : ℝ) < d
  log_degree : 1 < log d
  log_log : (2 : ℝ) * N + 1 ≤ base d
  last : E 4 d ^ (2 * N) ≤ d

variable {N d : ℕ}

theorem eventually_growth (N : ℕ) : ∃ D : ℕ, ∀ d ≥ D, Growth N d := by
  obtain ⟨A, hA⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0 : ℝ) < 1)).def
      (show 0 < 1 / ((2 : ℝ) * N + 1) by positivity))
  obtain ⟨D, hD⟩ := exists_nat_gt (exp (max A (exp (2 * (N : ℝ) + 1))))
  refine ⟨D, fun d hd => ?_⟩
  have hh := hD.trans_le (show (D : ℝ) ≤ d by exact_mod_cast hd)
  have he : 0 < (d : ℝ) := (exp_pos _).trans hh
  obtain ⟨ha, hb⟩ := max_lt_iff.mp ((Real.lt_log_iff_exp_lt he).mpr hh)
  have hl : 1 < log d := (Real.one_lt_exp_iff.mpr (by positivity)).trans hb
  have hp := lt_trans (zero_lt_one : (0 : ℝ) < 1) hl
  have h := hA _ ha.le
  simp only [Real.norm_eq_abs, Real.rpow_ofNat, Real.rpow_one, abs_of_nonneg hp.le,
    abs_of_nonneg (show 0 ≤ log (log d) ^ 4 by positivity)] at h
  rw [one_div, inv_mul_eq_div] at h
  have ht := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) * N + 1)).mp h
  refine ⟨Real.one_lt_exp_iff.mpr hp |>.trans_eq (Real.exp_log he),
    hl, ((Real.lt_log_iff_exp_lt hp).mpr hb).le, ?_⟩
  unfold E base
  rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le he, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [ht, show 0 ≤ log (log d) ^ 4 by positivity]

theorem Growth.base_one (h : Growth N d) : 1 ≤ base d :=
  le_trans (le_add_of_nonneg_left (by positivity)) h.log_log

theorem Growth.one (h : Growth N d) (j : ℕ) : 2 ≤ E j d := by
  have hs := one_le_pow₀ h.base_one (n := j)
  exact (by linarith only [hs, Real.add_one_le_exp (base d ^ j)] : (2 : ℝ) ≤ exp (base d ^ j))

theorem Growth.round (h : Growth N d) (j : ℕ) :
    (⌈E j d⌉₊ : ℝ) ≤ E j d ^ 2 := by
  have hh := h.one j
  have hs := Nat.ceil_lt_add_one (by linarith : 0 ≤ E j d)
  nlinarith only [hh, hs]

theorem Growth.next (h : Growth N d) (j : ℕ) :
    E j d ^ (2 * N) ≤ E (j + 1) d := by
  unfold E
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat, pow_succ',
    mul_le_mul_iff_left₀ (pow_pos (lt_of_lt_of_le zero_lt_one h.base_one) j)]
  linarith only [h.log_log]

theorem Growth.log_le (h : Growth N d) : log d ^ N ≤ L2 d := by
  have he : E 1 d = log d := by
    rw [E, pow_one, base, Real.exp_log (lt_trans zero_lt_one h.log_degree)]
  rw [← he]
  exact (pow_le_pow_right₀ (by linarith [h.one 1] : 1 ≤ E 1 d)
    (show N ≤ 2 * N by omega)).trans (h.next 1)

theorem Growth.two_le (h : Growth N d) : L2 d ^ N ≤ L3 d := by
  exact ((pow_le_pow_right₀ (by linarith [h.one 2] : 1 ≤ E 2 d)
    (show N ≤ 2 * N by omega)).trans (h.next 2)).trans (Nat.le_ceil _)

theorem Growth.three_le (h : Growth N d) : L3 d ^ N ≤ L4 d := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (h.round 3) N).trans ?_
  rw [← pow_mul]
  exact (h.next 3).trans (Nat.le_ceil _)

theorem Growth.four_le (h : Growth N d) : L4 d ^ N ≤ d := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (h.round 4) N).trans ?_
  rw [← pow_mul]
  exact h.last

end

end LinearArboricity.Scale
