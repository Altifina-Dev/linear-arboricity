import LinearArboricity.BodyScore

/-! Numerical bounds for the expander extraction. -/

open Finset Real LinearArboricity.Scale
open scoped Classical

namespace LinearArboricity.Body

noncomputable section

def n0 (d : ℕ) := ⌈exp (L2 d ^ 2000)⌉₊
def cutoff (d : ℕ) : ℝ := d / L2 d ^ 11
def floorDeg (d : ℕ) : ℝ := d / L2 d ^ 12
def rate (d : ℕ) : ℝ := d / L2 d ^ 2100

structure Ready (d : ℕ) : Prop where
  degree : (1 : ℝ) < d
  scale : 16 ≤ L2 d

variable {d : ℕ}

lemma ready (h : Growth 2 d) : Ready d := by
  have hh := h.log_log
  norm_num at hh
  have ht := add_one_le_exp (base d ^ 2)
  exact ⟨h.degree, by unfold L2 E; nlinarith only [hh, ht]⟩

lemma Ready.one (h : Ready d) : 1 ≤ L2 d := by linarith only [h.scale]
lemma Ready.pos (h : Ready d) : 0 < L2 d := lt_of_lt_of_le zero_lt_one h.one
lemma Ready.dpos (h : Ready d) : (0 : ℝ) < d := lt_trans zero_lt_one h.degree
lemma Ready.floor_pos (h : Ready d) : 0 < floorDeg d :=
  div_pos h.dpos (pow_pos h.pos _)
lemma Ready.rate_pos (h : Ready d) : 0 < rate d :=
  div_pos h.dpos (pow_pos h.pos _)

lemma Ready.size (h : Ready d) : log (n0 d) ≤ L2 d ^ 2001 := by
  let t := L2 d ^ 2000
  have ht : 1 ≤ t := one_le_pow₀ h.one
  have he : 1 ≤ exp t := by linarith only [ht, add_one_le_exp t]
  have hx : 0 < (n0 d : ℝ) := lt_of_lt_of_le (exp_pos _) (Nat.le_ceil _)
  have hc : (n0 d : ℝ) ≤ exp t + 1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  rw [Real.log_le_iff_le_exp hx, pow_succ]
  refine hc.trans (le_trans ?_ (exp_le_exp.mpr (show t + 1 ≤ t * L2 d by
    nlinarith only [h.scale, ht])))
  rw [Real.exp_add]
  linarith only [he, mul_le_mul_of_nonneg_left h2 (exp_pos t).le]

lemma Ready.loss (h : Ready d) : 4 * rate d * L2 d ^ 2001 ≤ cutoff d / 4 := by
  have hs : 16 * L2 d ^ 2001 * L2 d ^ 11 ≤ L2 d ^ 2100 := by
    rw [mul_assoc, ← pow_add]
    refine le_trans (mul_le_mul_of_nonneg_right h.scale (pow_nonneg h.pos.le _)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h.one (by decide)
  unfold rate cutoff
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_div]
  have hp := h.pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs h.dpos.le]

lemma Ready.floor_le (h : Ready d) : 2 * floorDeg d ≤ cutoff d / 4 := by
  have hp := h.pos
  unfold floorDeg cutoff
  rw [← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by positivity),
    pow_succ (L2 d) 11]
  linarith only [mul_le_mul_of_nonneg_left (show 8 ≤ L2 d by linarith only [h.scale])
    (mul_nonneg h.dpos.le (pow_nonneg hp.le 11))]

end
end LinearArboricity.Body
