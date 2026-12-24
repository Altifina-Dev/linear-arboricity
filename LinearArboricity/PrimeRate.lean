import LinearArboricity.PrimeTests
import LinearArboricity.WaitingTransferRound

/-!
Large sets retained from an older split have a larger exponent
in their failure estimate, even when the new graph is small.
-/

open Finset Real
open scoped Classical

namespace LinearArboricity.Transfer

variable {K p d : ℕ} {x y : ℝ}

noncomputable def rate (p : ℕ) (x : ℝ) := x / (8 * log p ^ 2)
noncomputable def cap (p : ℕ) (x : ℝ) := x / (4 * log p ^ 3)

lemma rate_ge (hp : Large K p) (h : p ≤ d) (hx : log d ^ 12 ≤ x) :
    height d ^ 2 ≤ rate p x := by
  have ha := hp.pos
  have hb : log p ≤ log d := Real.log_le_log hp.cover.pos (by exact_mod_cast h)
  have hc : 1 ≤ log d := by linarith only [hp.log, hb]
  rw [rate,le_div_iff₀ (by positivity)]
  have he : log d ^ 6 ≤ log d ^ 12 := pow_le_pow_right₀ hc (by decide)
  have hf := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hb 2) (pow_nonneg
    (by linarith only [hc] : 0 ≤ log d) 4)
  unfold height
  linarith only [he,hf,hx,sq_nonneg (log d ^ 3)]

lemma rate_tail (hp : Large K p) (hx : 0 ≤ x) (hy : y ≤ 2*x*p) :
    rate p x + 1/scale p^2 * exp (log p)*y ≤ log p * cap p x := by
  have h := hp.pos
  have hh := hp.cover.pos
  have hz : log p ≤ (p:ℝ) := (Real.log_le_sub_one_of_pos hh).trans (sub_le_self _ zero_le_one)
  have hs : (p:ℝ)^5 ≤ scale p^2 := by
    rw [scale,← pow_mul]
    exact pow_le_pow_right₀ hp.one (by decide)
  have hu : 16 ≤ (p:ℝ) := by linarith only [hp.log,hz]
  have hv : 16*(p:ℝ)^2*log p^2 ≤ scale p^2 := by
    refine le_trans ?_ hs
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le hz 2) (sq_nonneg (p:ℝ))
    linarith only [this,mul_le_mul_of_nonneg_right hu (pow_nonneg hh.le 4)]
  have hw : 1/scale p^2 * exp (log p)*y ≤ rate p x := by
    have := hh.trans_le hp.d_le
    rw [exp_log hh,one_div,mul_assoc,inv_mul_eq_div,rate,div_le_div_iff₀ (by positivity)
      (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ (p:ℝ)*log p^2),
      mul_le_mul_of_nonneg_right hv hx]
  refine (add_le_add_left hw _).trans ?_
  unfold cap rate
  exact le_of_eq (by field_simp; ring)

lemma rate_row (hp : Large K p) (hx : log p ^ 12 ≤ x) (hy : y ≤ 2*x*p) :
    4*(1+2*y*(2*fee (height p))) ≤ rate p x := by
  have h := hp.pos
  have hh := hp.cover.pos
  have hz : log p ≤ (p:ℝ) := (Real.log_le_sub_one_of_pos hh).trans (sub_le_self _ zero_le_one)
  have hu : 512 ≤ (p:ℝ) := by linarith only [hp.log,hz]
  have hs : (p:ℝ)^4 ≤ exp (10*height p) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,Nat.cast_ofNat,height]
    nlinarith only [hp.log]
  have hv : 512*(p:ℝ)*log p^2 ≤ exp (10*height p) := by
    refine le_trans ?_ hs
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le hz 2) hh.le
    linarith only [this,mul_le_mul_of_nonneg_right hu (pow_nonneg hh.le 3)]
  have hw : 16*y*fee (height p) ≤ rate p x/2 := by
    have hx' := (pow_nonneg h.le 12).trans hx
    rw [fee,exp_neg,← div_eq_mul_inv,rate,div_div,div_le_div_iff₀
      (Real.exp_pos _) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg (log p)),
      mul_le_mul_of_nonneg_right hv hx']
  nlinarith only [hw,rate_ge hp le_rfl hx,hp.height]

end LinearArboricity.Transfer
