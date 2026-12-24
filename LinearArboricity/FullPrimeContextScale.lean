import LinearArboricity.FullPrimeRadius

/-! Comparing the primed scales at p and p + 2. Only the degree
used for transfer needs increasing. The initial local orders and
the final window length are taken at p. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Scale Splitting Terminal

variable {p K : ℕ}

lemma log_shift (h : Transfer.Large K p) :
    log p ≤ log (↑(p+2:ℕ):ℝ) ∧ log (↑(p+2:ℕ):ℝ) ≤ log p + 2/p ∧
    log (↑(p+2:ℕ):ℝ) ≤ log p + 1 := by
  have hp := h.cover.pos
  have hl := Real.log_le_sub_one_of_pos hp
  have he : 2 ≤ (p:ℝ) := by linarith only [hl,h.log]
  have hi := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (p:ℝ)+2) hp)
  rw [Real.log_div (by positivity) hp.ne',
    show ((p:ℝ)+2)/p - 1 = 2/p by field_simp; ring] at hi
  push_cast
  exact ⟨Real.log_le_log hp (by linarith),by linarith only [hi],
    by linarith only [hi,(div_le_one hp).mpr he]⟩

lemma scale_shift (h : Transfer.Large K p) : L2 (p+2)^10 ≤ 2*L2 p^10 := by
  have hp := h.cover.pos
  have hl := h.pos
  have ha := log_shift h
  have hq := hl.trans_le ha.1
  have hb : base (p+2) - base p ≤ (2/p)/log p := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hq hl)
    rw [Real.log_div hq.ne' hl.ne'] at hh
    refine hh.trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne']
    linarith only [ha.2.1]
  have hc : base (p+2) + base p ≤ 2*log p := by
    unfold base
    linarith only [ha.2.2,Real.log_le_sub_one_of_pos hq,Real.log_le_sub_one_of_pos hl]
  have h0 : 0 ≤ base (p+2) + base p := add_nonneg
    (Real.log_nonneg (by linarith only [h.log,ha.1]))
    (Real.log_nonneg (by linarith only [h.log]))
  have hd := mul_le_mul hb hc h0 (by positivity)
  rw [show (2/p)/log p * (2*log p) = (4:ℝ)/p by field_simp; norm_num] at hd
  have he : (40:ℝ)/p ≤ 1/2 := by
    rw [div_le_iff₀ hp]
    linarith only [h.log,Real.log_le_sub_one_of_pos hp]
  unfold L2 E
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_log (by norm_num : (0:ℝ) < 2),
    ← Real.exp_add,Real.exp_le_exp]
  norm_num
  simp only [div_eq_mul_inv] at he hd
  linarith only [he,hd,Trace.log_two]

lemma radii_shift (h : Transfer.Large K p) (hw : LargeWalk (p+2)) :
    Body.radius p ≤ Body.radius (p+2) ∧
    Diffusion.time (p+2) ≤ Body.radius p ∧ 2*Free.girth (p+2) ≤ Body.radius p := by
  have hl := h.pos
  have ha := log_shift h
  have hq := hl.trans_le ha.1
  have h1 : 1 ≤ log p := by linarith only [h.log]
  have hx : log (↑(p+2:ℕ):ℝ) ^ 30 ≤ 2 * log p ^ 30 := by
    refine (pow_le_pow_left₀ hq.le
      (show log (↑(p+2:ℕ):ℝ) ≤ 101/100 * log p by linarith only [ha.2.2,h.log]) _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hl.le _)
  have he := (pow_le_pow_right₀ h1 (by decide : 31 ≤ 32)).trans
    (Nat.le_ceil (log p^32))
  rw [pow_succ' (log p) 30] at he
  refine ⟨Nat.ceil_mono (pow_le_pow_left₀ hl.le ha.1 _),?_,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hw.base_one)
      ((Diffusion.time_bound hw).2.2.trans ?_)
    exact ha.2.2.trans ((by nlinarith only [h.log] : log p + 1 ≤ log p ^ 2).trans
      ((pow_le_pow_right₀ h1 (by decide : 2 ≤ 32)).trans (Nat.le_ceil _)))
  · apply Nat.cast_le (α := ℝ) |>.mp
    unfold Free.girth Body.radius
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [he,hx,one_le_pow₀ h1 (n := 30),
      mul_le_mul_of_nonneg_right h.log (pow_nonneg hl.le 30),
      Nat.ceil_lt_add_one (pow_nonneg hq.le 30)]

end LinearArboricity.Payment.Prime
