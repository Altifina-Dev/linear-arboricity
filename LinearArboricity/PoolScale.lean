import LinearArboricity.PoolOutput
import LinearArboricity.StageScale

/-! Scale comparisons for the pool probabilities. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Pool

open Body Stage Scale

structure Large (d : ℕ) : Prop where
  regular : Body.Ready d
  growth : Growth 33 d
  costs : Growth 300 d
  sizes : Growth 5000 d

variable {d q : ℕ}

lemma eventually_large : ∃ D : ℕ, ∀ d ≥ D, Large d := by
  obtain ⟨A, hA⟩ := eventually_growth 2
  obtain ⟨B, hB⟩ := eventually_growth 33
  obtain ⟨C, hC⟩ := eventually_growth 300
  obtain ⟨E, hE⟩ := eventually_growth 5000
  exact ⟨max (max A B) (max C E), fun d hd =>
    ⟨Body.ready (hA d (by omega)), hB d (by omega), hC d (by omega), hE d (by omega)⟩⟩

lemma Large.four (h : Large d) : 2 ≤ L4 d := (h.growth.one _).trans (Nat.le_ceil _)
lemma Large.one (h : Large d) : 1 ≤ L4 d := by linarith only [h.four]
lemma Large.pos (h : Large d) : 0 < L4 d := by linarith only [h.four]

lemma Large.tau (h : Large d) : 0 ≤ Scale.tau d ∧ Scale.tau d ≤ 1 := by
  unfold Scale.tau
  have hh : 2 ≤ L3 d := (h.growth.one _).trans (Nat.le_ceil _)
  have hp : 0 < L3 d := by linarith
  refine ⟨div_nonneg zero_le_one (pow_nonneg hp.le _), ?_⟩
  rw [div_le_iff₀ (pow_pos hp 8), one_mul]
  exact one_le_pow₀ (by linarith)

lemma Large.log (h : Large d) : Real.log d ≤ L2 d :=
  le_trans (by simpa using pow_le_pow_right₀ h.growth.log_degree.le (show 1 ≤ 33 by decide))
    h.growth.log_le

lemma Large.log_n (_h : Large d) : L2 d ^ 2000 ≤ Real.log (n0 d) := by
  have he : exp (L2 d ^ 2000) ≤ (n0 d : ℝ) := Nat.le_ceil _
  exact (Real.le_log_iff_exp_le ((exp_pos _).trans_le he)).mpr he

lemma Large.scale (h : Large d) : L2 d ≤ Real.log (n0 d) := by
  exact le_trans (by simpa using pow_le_pow_right₀ h.regular.one (show 1 ≤ 2000 by decide)) h.log_n

lemma Large.dom (h : Large d) : d ≤ n0 d := by
  have he := (h.log.trans h.scale)
  have hn : (0 : ℝ) < n0 d := (exp_pos _).trans_le (Nat.le_ceil _)
  exact_mod_cast (Real.log_le_log_iff h.regular.dpos hn).mp he

lemma Large.times (h : Large d) :
    1024 * Real.log (n0 d) ≤ L2 d ^ 2004 := by
  have hh : 1024 ≤ L2 d ^ 3 :=
    le_trans (by norm_num : (1024 : ℝ) ≤ 16 ^ 3)
      (pow_le_pow_left₀ (by norm_num) h.regular.scale 3)
  rw [show 2004 = 3 + 2001 by rfl, pow_add]
  exact mul_le_mul hh h.regular.size (zero_le_one.trans (h.regular.one.trans h.scale))
    (pow_nonneg h.regular.pos.le 3)

lemma Large.bounds (h : Large d) : Sizes d := by
  have hl := h.regular.one.trans h.scale
  have hs : (32 : ℝ) ≤ n0 d := by
    refine le_trans (b := L2 d ^ 2) ?_ ?_
    · nlinarith only [h.regular.scale]
    · refine le_trans (pow_le_pow_right₀ h.regular.one (show 2 ≤ 2000 by decide)) ?_
      refine le_trans ?_ (Nat.le_ceil _)
      linarith only [Real.add_one_le_exp (L2 d ^ 2000)]
  refine ⟨h.regular, h.growth, hs, h.dom, hl, h.times.trans ?_, ?_, h.one⟩
  · exact (pow_le_pow_right₀ h.regular.one (show 2004 ≤ 3000 by decide)).trans (Nat.le_ceil _)
  · exact (Real.rpow_lt_rpow_of_exponent_lt h.regular.degree
      (show (0.01 : ℝ) < 1 by norm_num)).trans_eq (Real.rpow_one _)

lemma Large.separate (h : Large d) : L2 d ^ 5000 ≤ L4 d := by
  have hh : 2 ≤ L3 d := (h.growth.one _).trans (Nat.le_ceil _)
  exact h.sizes.two_le.trans (le_trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ L3 d) (show 1 ≤ 5000 by decide)) h.sizes.three_le)

lemma Large.tail (h : Large d) : 256 * L4 d ^ 2 * Real.log (n0 d) ≤ L4 d ^ 10 := by
  have hl := h.bounds.log
  have ht := h.times.trans ((pow_le_pow_right₀ h.regular.one
    (show 2004 ≤ 5000 by decide)).trans h.separate)
  have hh := mul_le_mul_of_nonneg_right (show 256 * Real.log (n0 d) ≤ L4 d by
    linarith only [ht, hl]) (sq_nonneg (L4 d))
  refine le_trans ?_ (pow_le_pow_right₀ h.one (show 3 ≤ 10 by decide))
  linarith only [hh]

lemma Large.cut (h : Large d) : 1024 * Real.log (n0 d) * L2 d ^ 2100 ≤ L4 d ^ 10 := by
  refine le_trans (mul_le_mul_of_nonneg_right h.times (pow_nonneg h.regular.pos.le _)) ?_
  rw [← pow_add]
  refine le_trans (pow_le_pow_right₀ h.regular.one (show 2004 + 2100 ≤ 5000 by decide)) ?_
  exact h.separate.trans (by simpa using pow_le_pow_right₀ h.one (show 1 ≤ 10 by decide))

end LinearArboricity.Pool
