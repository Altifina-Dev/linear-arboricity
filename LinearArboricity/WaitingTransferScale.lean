import LinearArboricity.WaitingTransferChoose
import LinearArboricity.WaitingProtect

/-! Scale comparisons for the transfer round, uniform in the graph order. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Transfer
open Scale

def r0 : ℕ := 100000
noncomputable def scale (d : ℕ) : ℝ := (d : ℝ) ^ r0
noncomputable def height (d : ℕ) := log d ^ 2 / 4
noncomputable def width (d : ℕ) := ⌈log d ^ 6⌉₊
noncomputable def allowance (d : ℕ) := width d / (4 * log d ^ 3)
noncomputable def limit (d : ℕ) := exp (3 * log d ^ 2 / log (log d))

structure Large (K d : ℕ) : Prop where
  cover : Cover.Large d
  growth : Growth (K + r0) d

variable {K d : ℕ}

lemma eventually_large (K : ℕ) : ∃ D : ℕ, ∀ d ≥ D, Large K d := by
  obtain ⟨A, hA⟩ := Cover.eventually_large
  obtain ⟨B, hB⟩ := eventually_growth (K + r0)
  exact ⟨max A B, fun d hd => ⟨hA d (by omega), hB d (by omega)⟩⟩

lemma Large.log (h : Large K d) : 1000 ≤ Real.log d := h.cover.log_bound
lemma Large.pos (h : Large K d) : 0 < Real.log d := by linarith only [h.log]
lemma Large.one (h : Large K d) : (1 : ℝ) ≤ d := h.growth.degree.le
lemma Large.two (h : Large K d) : (2 : ℝ) ≤ d := by
  exact_mod_cast (show 2 ≤ d from le_trans (by decide : 2 ≤ 32) h.cover.degree)

lemma Large.control (h : Large K d) :
    3 ≤ Real.log (Real.log d) ∧ K ≤ Real.log d ∧ 2 * r0 ≤ Real.log d := by
  have he := h.growth.log_log
  unfold base at he
  rw [Nat.cast_add] at he
  have hr : (2 : ℝ) ≤ r0 := by exact_mod_cast (show 2 ≤ r0 by decide)
  have hk := Nat.cast_nonneg (α := ℝ) K
  have ht := Real.log_le_sub_one_of_pos h.pos
  exact ⟨by linarith only [he, hr, hk], by linarith only [ht, he, hr, hk],
    by linarith only [ht, he, hr, hk]⟩

lemma Large.width (h : Large K d) : Transfer.width d ≤ d := Nat.ceil_le.mpr h.cover.size

lemma Large.height (h : Large K d) : 100 ≤ Transfer.height d := by
  unfold Transfer.height
  nlinarith only [h.log]

lemma Large.d_le (h : Large K d) : (d : ℝ) ≤ scale d := by
  simpa using pow_le_pow_right₀ h.one (show 1 ≤ r0 by decide)

lemma Large.budget (h : Large K d) : Transfer.height d ^ 2 + 1 ≤ scale d / 40 := by
  have ht := h.cover.power.2.1
  have hh : 1 ≤ Real.log d ^ 4 := one_le_pow₀ (by linarith only [h.log])
  unfold Transfer.height
  linarith only [ht, hh, h.cover.size, h.d_le]

lemma Large.capacity (h : Large K d) :
    limit d * (scale d ^ 2 / 2) ≤ exp (10 * Transfer.height d) / 2 := by
  have hd : scale d = exp (r0 * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log h.cover.pos]
    rfl
  unfold limit Transfer.height
  rw [hd, ← mul_div_assoc, sq (exp _), ← exp_add, ← exp_add,
    div_le_div_iff_of_pos_right (by norm_num), Real.exp_le_exp]
  have hl := h.control.1
  have hh : 3 * Real.log d ^ 2 / Real.log (Real.log d) ≤ Real.log d ^ 2 :=
    (div_le_iff₀ (by linarith only [hl])).mpr
      (by linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (Real.log d))])
  linarith only [hh, mul_le_mul_of_nonneg_right h.control.2.2 h.pos.le, sq_nonneg (Real.log d)]

lemma Large.hits (h : Large K d) {x : ℝ} (hx : x ≤ 2 * (Transfer.width d : ℝ) * d) :
    Transfer.height d ^ 2 + 1 / scale d ^ 2 * exp (Real.log d) * x ≤
      Real.log d * allowance d := by
  have hp := h.pos
  have hd := h.cover.pos
  have hs : (d : ℝ) ^ 4 ≤ scale d ^ 2 := by
    unfold scale
    rw [← pow_mul]
    exact pow_le_pow_right₀ h.one (by decide)
  have hw : (Transfer.width d : ℝ) ≤ d := by exact_mod_cast h.width
  have hx' : 1 / scale d ^ 2 * exp (Real.log d) * x ≤ 1 := by
    rw [Real.exp_log hd, one_div, mul_assoc, inv_mul_eq_div,
      div_le_iff₀ (pow_pos (hd.trans_le h.d_le) 2), one_mul]
    have ht : 2 * (d : ℝ) ^ 3 ≤ d ^ 4 := by
      linarith only [mul_le_mul_of_nonneg_right h.two (pow_nonneg hd.le 3)]
    linarith only [hs, ht, mul_le_mul_of_nonneg_left hx hd.le,
      mul_le_mul_of_nonneg_right hw (sq_nonneg (d : ℝ))]
  have hh : Real.log d ^ 4 / 4 ≤ Real.log d * allowance d := by
    unfold allowance Transfer.width
    rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.log d ^ 6)) hp.le]
  have ht : 100 ≤ Real.log d ^ 4 := by
    have := pow_le_pow_right₀ (h.growth.log_degree.le) (show 1 ≤ 4 by decide)
    linarith only [h.log, this]
  unfold Transfer.height
  linarith only [hh, ht, hx']

end LinearArboricity.Transfer
