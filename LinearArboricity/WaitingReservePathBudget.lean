import LinearArboricity.WaitingReserveSegments

/-! Probability budget for the sparse-activation requirement. The
number of walks is controlled using the degree of a group. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.SparsePaths
open Payment Fragments Links Scale Body Scores

variable {d n m K : ℕ}

noncomputable def width (d : ℕ) := 128*window d * log (L2 d)
noncomputable def slope (d : ℕ) := 80 * log (L2 d)
noncomputable def many (d : ℕ) := exp (16*window d * log (L2 d))

lemma log_scale (h : Pool.Large d) (hd : Transfer.Large K d) : 1 ≤ log (L2 d) :=
  (show 1 ≤ log (log d) by linarith only [hd.control.1]).trans (Real.log_le_log hd.pos h.log)

lemma window_lower (h : Pool.Large d) (hd : Transfer.Large K d) :
    log d ≤ (window d:ℝ) := h.log.trans (blockSize_low hd (by decide : 1 ≤ 500))

lemma slope_pos (h : Pool.Large d) (hd : Transfer.Large K d) : 0 ≤ slope d :=
  mul_nonneg (by norm_num) (zero_le_one.trans (log_scale h hd))

lemma width_pos (h : Pool.Large d) (hd : Transfer.Large K d) : 0 ≤ width d :=
  mul_nonneg (by positivity) (zero_le_one.trans (log_scale h hd))

lemma many_lower (h : Pool.Large d) (hd : Transfer.Large K d)
    (hm : 0 < m) (hm' : (m:ℝ) ≤ L2 d) :
    (((8*window d)*m^(8*window d):ℕ):ℝ) ≤ many d := by
  have hw : 0 < (window d:ℝ) := hd.pos.trans_le (window_lower h hd)
  have he : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hh : log m ≤ log (L2 d) := Real.log_le_log he hm'
  have hg := mul_le_mul_of_nonneg_left (log_scale h hd) hw.le
  have hu := mul_le_mul_of_nonneg_left hh hw.le
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,many,
    ← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hg,hu,Real.log_le_sub_one_of_pos
    (by positivity : 0 < 8*(window d:ℝ))]

lemma path_cost (h : Pool.Large d) (hd : Transfer.Large K d) :
    many d * exp (-(width d)/4) ≤ allowance d/2 := by
  have hp := h.regular.dpos
  have hw := window_lower h hd
  have ht := mul_le_mul_of_nonneg_left (log_scale h hd) (Nat.cast_nonneg (α := ℝ) (window d))
  unfold Fragments.allowance
  rw [many,width,← Real.exp_add,← Real.le_log_iff_exp_le (by positivity),
    Real.log_div (by positivity) (by norm_num),Real.log_div (by norm_num) (by positivity),
    Real.log_pow,Real.log_one]
  push_cast
  linarith only [ht,hw,hd.log,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma path_width (h : Pool.Large d) (hd : Transfer.Large K d) (hn : n ≤ 8*window d) :
    4*(1+2*n*allowance d) ≤ width d := by
  have hc : allowance d ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hd.one)
  have hs : (n:ℝ) ≤ 8*window d := by exact_mod_cast hn
  have ht := mul_le_mul_of_nonneg_left (log_scale h hd) (Nat.cast_nonneg (α := ℝ) (window d))
  unfold width
  linarith only [ht,window_lower h hd,hd.log,hs,mul_le_mul_of_nonneg_left hc
    (Nat.cast_nonneg (α := ℝ) n)]

lemma path_tail (h : Pool.Large d) (hd : Transfer.Large K d) (hn : n ≤ 8*window d) :
    width d + activation d * exp (slope d) * n ≤ slope d * (3*window d) := by
  have he : exp (slope d) = L2 d ^ 80 := by
    have hh := Real.exp_nat_mul (log (L2 d)) 80
    rw [Real.exp_log h.regular.pos] at hh
    simpa [slope] using hh
  have hh : activation d * exp (slope d) ≤ 1 := by
    rw [he,activation,one_div,inv_mul_le_iff₀ (pow_pos h.regular.pos _),mul_one]
    exact pow_le_pow_right₀ h.regular.one (by decide)
  have hs : (n:ℝ) ≤ 8*window d := by exact_mod_cast hn
  have ht := mul_le_mul_of_nonneg_left (log_scale h hd) (Nat.cast_nonneg (α := ℝ) (window d))
  unfold width slope
  unfold slope at hh
  linarith only [ht,hs,Nat.cast_nonneg (α := ℝ) (window d),
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n)]

end LinearArboricity.Terminal.SparsePaths
