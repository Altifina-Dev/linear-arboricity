import LinearArboricity.Schedule
import LinearArboricity.LoadSizes
import Mathlib.Algebra.BigOperators.Fin

/-! Initial and final costs in §8.3. We use q for the number of colors
apart from the receiver, so d = 2q + 1 in this file. -/

open Real Finset

namespace LinearArboricity.Stage

open Scale

variable {m q r d : ℕ} {ks : List ℕ} {θ : ℝ}

noncomputable def minimum (d : ℕ) := 2 ^ Nat.clog 2 (⌈E 4 d⌉₊ ^ 10)

theorem minimum_power (d : ℕ) : Dyadic (minimum d) := ⟨_,rfl⟩

theorem minimum_bound (d : ℕ) : L4 d ^ 10 ≤ (minimum d : ℝ) := by
  unfold minimum L4
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (⌈E 4 d⌉₊ ^ 10)

theorem minimum_lt (h : Growth 300 d) : (minimum d : ℝ) < 2 * L4 d ^ 10 := by
  have he : (2 : ℝ) ≤ L4 d := (h.one 4).trans (Nat.le_ceil _)
  let a := ⌈E 4 d⌉₊ ^ 10
  have ha : 1 < a := by
    have hh := one_lt_pow₀ (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) he) (by decide : 10 ≠ 0)
    unfold L4 at hh
    exact_mod_cast hh
  have hb := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) ha
  have hc : 2 ^ Nat.clog 2 a < 2 * a := by
    have hp := Nat.clog_pos (by decide : 1 < 2) ha
    calc
      _ = 2 ^ ((Nat.clog 2 a).pred + 1) :=
        congrArg (fun i : ℕ => (2 : ℕ) ^ i) (Nat.succ_pred_eq_of_pos hp).symm
      _ < _ := by rw [pow_succ']; omega
  unfold minimum L4
  exact_mod_cast hc

theorem enough (h : Growth 300 d) (he : d = 2 * q + 1) : 3 * minimum d ≤ q := by
  have ha : (2 : ℝ) ≤ L4 d := (h.one 4).trans (Nat.le_ceil _)
  have ho : 1 ≤ L4 d := by linarith only [ha]
  have hb : (16 : ℝ) ≤ L4 d ^ 4 :=
    le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ 4) (pow_le_pow_left₀ (by norm_num) ha _)
  have hc : L4 d ^ 4 * L4 d ^ 10 ≤ d := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ ho (by decide : 4 + 10 ≤ 300)).trans h.four_le
  have hf : 6 * (minimum d : ℝ) < d := by
    linarith only [hc, minimum_lt h,
      mul_le_mul_of_nonneg_right hb (show 0 ≤ L4 d ^ 10 by positivity),
      one_le_pow₀ (n := 10) ho]
  have hn : 6 * minimum d < d := by exact_mod_cast hf
  omega

theorem Schedule.total (h : Schedule m q ks r) :
    ∑ i : Fin ks.length, 2 * ks.get i ≤ 2 * q + 1 := by
  have hs : ∑ i : Fin ks.length, ks.get i = ks.sum := by
    rw [← Fin.sum_ofFn, List.ofFn_get]
  rw [← mul_sum, hs]
  have := h.sum
  omega

theorem Schedule.sizes (h : Schedule (minimum d) q ks r) (he : d = 2 * q + 1)
    (hd : Ready d θ) (ht : 0 < θ) :
    Cycles.Sizes d θ (tau d) (L2 d) ((2 * r + 1 : ℕ) : ℝ) := by
  apply hd.sizes ht
  · have hh : (2 : ℝ) ≤ L4 d := (hd.growth.one 4).trans (Nat.le_ceil _)
    have hl := h.remainder.1
    have hc : L4 d ≤ L4 d ^ 10 := by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ L4 d) (by decide : 1 ≤ 10)
    exact (hc.trans (minimum_bound d)).trans (by exact_mod_cast
      (show minimum d ≤ 2 * r + 1 by omega))
  · have := h.sum
    exact_mod_cast (show 2 * r + 1 ≤ d by omega)

theorem start (h : Growth 300 d) (he : d = 2 * q + 1) :
    ∃ (ks : List ℕ) (r : ℕ), ks ≠ [] ∧ Schedule (minimum d) q ks r := by
  have hh := enough h he
  obtain ⟨ks,r,hs⟩ := schedule_exists (minimum_power d) (show 2 * minimum d ≤ q by omega)
  refine ⟨ks,r,?_,hs⟩
  intro hk
  have := hs.remainder.2
  have ht := hs.sum
  rw [hk, List.sum_nil] at ht
  omega

end LinearArboricity.Stage
