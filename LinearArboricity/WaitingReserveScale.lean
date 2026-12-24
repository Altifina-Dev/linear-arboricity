import LinearArboricity.WaitingScoreReady
import LinearArboricity.FamilyCases

/-! A bound on the number of short connections and hence on the
number of families using any one position. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores

variable {d n K : ℕ}

lemma room_bound (h : Transfer.Large K d) (hk : Transfer.r0*12+6 ≤ K) {i : ℕ} (hi : i ≤ 5000) :
    L2 d ^ i ≤ Scores.unit d := by
  have hh : 1 ≤ L2 d := by linarith only [big h]
  have h3 : 1 ≤ L3 d := (one_le_pow₀ hh).trans h.growth.two_le
  have h4 : 1 ≤ L4 d := (one_le_pow₀ h3).trans h.growth.three_le
  have hr : 100000 ≤ Transfer.r0 := by decide
  have h1 : L3 d ≤ L4 d := le_trans
    (by simpa using pow_le_pow_right₀ h3 (show 1 ≤ K+Transfer.r0 by omega)) h.growth.three_le
  have h2 : L4 d ≤ d := le_trans
    (by simpa using pow_le_pow_right₀ h4 (show 1 ≤ K+Transfer.r0 by omega)) h.growth.four_le
  refine le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) (by unfold Scores.unit; positivity) ?_
  rw [unit_eq,← pow_mul]
  exact (pow_le_pow_right₀ hh (show i*100 ≤ K+Transfer.r0 by omega)).trans
    (h.growth.two_le.trans (h1.trans h2))

lemma window_ball (h : Pool.Large d) (hd : Transfer.Large K d) :
    (d+1)^window d ≤ n0 d := by
  have hh : log ((d:ℝ)+1) ≤ 2*L2 d := by
    have hu : (d:ℝ) + 1 ≤ 2*d := by linarith only [h.regular.degree]
    refine (Real.log_le_log (by positivity) hu).trans ?_
    rw [Real.log_mul (by norm_num) h.regular.dpos.ne']
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),h.log,h.regular.one]
  have hw : (window d:ℝ) ≤ 2*L2 d ^ 500 := blockSize_high hd _
  have hx : (window d:ℝ) * log ((d:ℝ)+1) ≤ L2 d ^ 2000 := by
    have he := mul_le_mul hw hh (Real.log_nonneg (by simp))
      (mul_nonneg (by norm_num) (pow_nonneg h.regular.pos.le _))
    refine he.trans ?_
    rw [mul_mul_mul_comm,← pow_succ,show 500+1=501 by rfl]
    linarith only [scale_gap hd (by decide : 501 < 2000),pow_nonneg h.regular.pos.le 501]
  have he : ((d:ℝ)+1)^window d ≤ n0 d := by
    refine le_trans ?_ (Nat.le_ceil _)
    rwa [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  exact_mod_cast he

lemma qualify_bound (h : Pool.Large d) (hd : Transfer.Large K d)
    (hk : Transfer.r0*12+6 ≤ K) (hn : (n:ℝ) ≤ L2 d ^ 25) :
    ((n0 d * (n0 d ^ 2) ^ (1 + (3*n+1)*n) : ℕ) : ℝ) ≤ exp (Scores.unit d) := by
  have hh := size_exponent h hn
  have hp := h.regular.pos
  have hx : 0 < (n0 d:ℝ) := by linarith only [h.bounds.large]
  have hu := mul_le_mul hh h.regular.size (hp.le.trans h.scale) (by positivity)
  rw [← pow_add,show 2000+2001=4001 by rfl] at hu
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul hx.ne' (by positivity),Real.log_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  refine le_trans ?_ (room_bound hd hk (by decide : 4002 ≤ 5000))
  linarith only [hu,h.regular.size,scale_gap hd (by decide : 4001 < 4002),
    pow_le_pow_right₀ h.regular.one (by decide : 2001 ≤ 4001),pow_nonneg hp.le 4001]

end LinearArboricity.Terminal.Project
