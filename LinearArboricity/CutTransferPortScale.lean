import LinearArboricity.CutTransferPoolStart

/-! Scale comparisons for changing pool masses and deleting payments in §11. -/

open Real
open scoped Classical

namespace LinearArboricity.Cut

open Body Scale

variable {d : ℕ} {t : ℝ}

structure PortScale (d : ℕ) (t : ℝ) : Prop where
  old : L2 d ^ 12 * (1/L4 d) ≤ 1/L3 d ^ 18
  small : 12 * (1/L3 d ^ 18) + (2/(L3 d ^ 9)^4 + 2*(1/L3 d ^ 30)) ≤
    1/L2 d ^ 2100 / 2 / 16
  deletion : L3 d ^ 9 / t * (2/tau d) ≤ 1/L3 d ^ 18
  ratio : 1/L2 d ^ 2100 / 200 ≤ 1/L2 d ^ 2100 / 2 / 64 - L3 d ^ 9 / t * (2/tau d)

set_option maxRecDepth 8192 in
theorem port_scale (g : Growth 3000 d) (hd : Ready d) (ht : L4 d ≤ t) : PortScale d t := by
  have h₂ := hd.pos
  have h₃ : 2 ≤ L3 d := (g.one 3).trans (Nat.le_ceil _)
  have hl : 1 ≤ L3 d := by linarith only [h₃]
  have hp := zero_lt_one.trans_le hl
  have h₄ := (pow_pos hp _).trans_le g.three_le
  have h₅ := h₄.trans_le ht
  have hu : 10000 * L2 d ^ 2100 ≤ L3 d := by
    have hh : 10000 ≤ L2 d ^ 4 :=
      (by norm_num : (10000 : ℝ) ≤ 16^4).trans
        (pow_le_pow_left₀ (by norm_num) hd.scale _)
    refine le_trans (mul_le_mul_of_nonneg_right hh (pow_nonneg h₂.le _)) ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ hd.one (by decide : 4+2100 ≤ 3000)).trans g.two_le
  have he : 1 / L3 d ≤ (1/L2 d ^ 2100) / 10000 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hu]
  have he' (i : ℕ) (hi : 1 ≤ i) : 1 / L3 d ^ i ≤ 1/L3 d :=
    one_div_le_one_div_of_le hp (le_self_pow₀ hl (by omega))
  have hd' : L3 d ^ 9 / t * (2/tau d) ≤ 1/L3 d ^ 18 := by
    have hh : 2 * L3 d ^ 35 ≤ t := by
      refine le_trans (mul_le_mul_of_nonneg_right h₃ (pow_nonneg hp.le _)) ?_
      rw [← pow_succ']
      exact ((pow_le_pow_right₀ hl (by decide : 35+1 ≤ 3000)).trans g.three_le).trans ht
    unfold tau
    field_simp
    linarith only [hh]
  refine ⟨?_, ?_, hd', ?_⟩
  · have hh : L2 d ^ 12 * L3 d ^ 18 ≤ L4 d := by
      have hh' := (pow_le_pow_right₀ hd.one (by decide : 12 ≤ 3000)).trans g.two_le
      refine le_trans (mul_le_mul_of_nonneg_right hh' (pow_nonneg hp.le _)) ?_
      rw [← pow_succ']
      exact (pow_le_pow_right₀ hl (by decide : 18+1 ≤ 3000)).trans g.three_le
    field_simp
    exact hh
  · rw [← pow_mul, show 9 * 4 = (36 : ℕ) by decide, ← mul_one_div 2]
    linarith only [he, he' 18 (by decide), he' 30 (by decide), he' 36 (by decide),
      one_div_pos.mpr hp]
  · linarith only [he, he' 18 (by decide), one_div_pos.mpr hp, hd']

end LinearArboricity.Cut
