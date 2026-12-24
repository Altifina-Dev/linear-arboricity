import LinearArboricity.Growth
import Mathlib.Data.Nat.Log

/-! The stage schedule of §8.3. The next size is a power of two, so each
coarse group can subsequently be divided by exact halvings. -/

open Real

namespace LinearArboricity.Stage

variable {m q k r : ℕ} {ks : List ℕ}

def Dyadic (k : ℕ) := ∃ i : ℕ, k = 2 ^ i

theorem Dyadic.pos (h : Dyadic k) : 0 < k := by
  obtain ⟨i, rfl⟩ := h
  positivity

theorem Dyadic.gap (hm : Dyadic m) (hk : Dyadic k) (h : m < k) : 2 * m ≤ k := by
  obtain ⟨i, rfl⟩ := hm
  obtain ⟨j, rfl⟩ := hk
  have he : i < j := lt_of_not_ge fun hh =>
    h.not_ge (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hh)
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by decide) he

structure Split (m q k : ℕ) : Prop where
  start : 3 * m ≤ q
  power : Dyadic k
  minimum : m ≤ k
  upper : 2 * k ≤ q
  lower : q < 4 * k
  remains : 2 * m ≤ q - k

theorem split_exists (hm : Dyadic m) (hq : 3 * m ≤ q) : ∃ k, Split m q k := by
  have hp := hm.pos
  let k := 2 ^ Nat.log 2 (q / 2)
  have hk : Dyadic k := ⟨_,rfl⟩
  have ha : k ≤ q / 2 := Nat.pow_log_le_self _ (by omega)
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (q / 2)
  rw [pow_succ] at hb
  change q / 2 < k * 2 at hb
  have hmk : m ≤ k := le_of_not_gt fun h => by have := hk.gap hm h; omega
  refine ⟨k, hq, hk, hmk, by omega, by omega, ?_⟩
  rcases hmk.eq_or_lt with he | he
  · omega
  · have := hm.gap hk he
    omega

inductive Schedule (m : ℕ) : ℕ → List ℕ → ℕ → Prop where
  | stop {r : ℕ} (lo : 2 * m ≤ r) (hi : r < 3 * m) : Schedule m r [] r
  | step {q k r : ℕ} {ks : List ℕ} (h : Split m q k)
      (tail : Schedule m (q - k) ks r) : Schedule m q (k :: ks) r

theorem schedule_exists (hm : Dyadic m) (hq : 2 * m ≤ q) :
    ∃ ks r, Schedule m q ks r := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : q < 3 * m
    · exact ⟨_, _, .stop hq h⟩
    obtain ⟨k, hk⟩ := split_exists hm (le_of_not_gt h)
    have hp := hk.power.pos
    have hu := hk.upper
    obtain ⟨ks, r, hr⟩ := ih (q - k) (by omega) hk.remains
    exact ⟨_, _, .step hk hr⟩

theorem Schedule.sum (h : Schedule m q ks r) : ks.sum + r = q := by
  induction h with
  | stop => simp
  | step h _ ih =>
    have := h.upper
    rw [List.sum_cons]
    omega

theorem Schedule.remainder (h : Schedule m q ks r) : 2 * m ≤ r ∧ r < 3 * m := by
  induction h with
  | stop lo hi => exact ⟨lo, hi⟩
  | step _ _ ih => exact ih

theorem Split.loss (h : Split m q k) :
    log ((q - k : ℕ) : ℝ) ≤ log q - 1 / 4 := by
  have hh := h.upper
  have hl := h.lower
  have hp := h.power.pos
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hk : (0 : ℝ) < (q - k : ℕ) := by exact_mod_cast (show 0 < q - k by omega)
  have he : (((q - k : ℕ) : ℝ) / q) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ hq (by norm_num)]
    exact_mod_cast (show (q - k) * 4 ≤ 3 * q by omega)
  have he' := Real.log_le_sub_one_of_pos (div_pos hk hq)
  rw [Real.log_div hk.ne' hq.ne'] at he'
  linarith only [he, he']

theorem Schedule.length (h : Schedule m q ks r) : (ks.length : ℝ) ≤ 4 * log q := by
  induction h with
  | @stop r lo hi =>
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    simp only [List.length_nil, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hr)
  | step h _ ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, h.loss]

end LinearArboricity.Stage
