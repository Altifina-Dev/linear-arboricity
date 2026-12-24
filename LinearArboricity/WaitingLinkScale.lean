import LinearArboricity.WaitingReturnScale

/-! Scale comparisons for the unprimed split. The cost-two group
length, segment length and block lengths include integer roundings. -/

open Real

namespace LinearArboricity.Terminal.Links
open Scale Transfer

variable {b K M D N d i j : ℕ}

noncomputable def blockSize (d i : ℕ) := ⌈L2 d^i⌉₊
noncomputable def hubThreshold (d : ℕ) := log d ^ ((1:ℝ)/4)

lemma hubThreshold_le (hd : Transfer.Large K d) : 8388608 ≤ hubThreshold d := by
  have he := hd.growth.log_log
  have hr : (10000:ℝ) ≤ r0 := by exact_mod_cast (show 10000 ≤ r0 by decide)
  rw [Nat.cast_add] at he
  rw [hubThreshold,Real.rpow_def_of_pos hd.pos]
  have h : (32:ℝ) ≤ log (log d) * (1/4) := by
    unfold Scale.base at he
    linarith only [he,hr,Nat.cast_nonneg (α := ℝ) K]
  refine le_trans ?_ (Real.exp_le_exp.mpr h)
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (show (2:ℝ) ≤ exp 1 by linarith only [Real.add_one_le_exp 1]) 32
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  linarith only [hh]

lemma log_cube (hd : Transfer.Large K d) : 1000*(log d)^3 ≤ L2 d := by
  have hr : 4 ≤ r0 := by decide
  have hh := pow_le_pow_right₀ hd.growth.log_degree.le (show 4 ≤ K + r0 by omega)
  rw [pow_succ'] at hh
  exact (mul_le_mul_of_nonneg_right hd.log (pow_nonneg hd.pos.le _)).trans
    (hh.trans hd.growth.log_le)

lemma big (hd : Transfer.Large K d) : 1000000000 ≤ L2 d := by
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hd.log 3
  linarith only [hh,log_cube hd]

lemma blockSize_low (hd : Transfer.Large K d) (hi : 1 ≤ i) :
    L2 d ≤ blockSize d i :=
  (show L2 d ≤ L2 d ^ i by
    simpa using pow_le_pow_right₀ (show 1 ≤ L2 d by linarith only [big hd]) hi).trans (Nat.le_ceil _)

lemma blockSize_high (hd : Transfer.Large K d) (i : ℕ) :
    (blockSize d i:ℝ) ≤ 2*L2 d^i := by
  have hh := one_le_pow₀ (show 1 ≤ L2 d by linarith only [big hd]) (n := i)
  have hu : (blockSize d i:ℝ) < L2 d^i + 1 := Nat.ceil_lt_add_one
    (by linarith only [hh])
  linarith only [hh,hu]

lemma power_bound (hd : Transfer.Large K d) (hi : i ≤ 1000) : L2 d ^ i ≤ d := by
  have hr : 1000 ≤ r0 := by decide
  have hu : 1 ≤ L2 d := by linarith only [big hd]
  have he : 1 ≤ L3 d := (one_le_pow₀ hu).trans hd.growth.two_le
  have hf : 1 ≤ L4 d := (one_le_pow₀ he).trans hd.growth.three_le
  have h1 : L3 d ≤ L4 d := le_trans
    (by simpa using pow_le_pow_right₀ he (show 1 ≤ K+r0 by omega)) hd.growth.three_le
  have h2 : L4 d ≤ d := le_trans
    (by simpa using pow_le_pow_right₀ hf (show 1 ≤ K+r0 by omega)) hd.growth.four_le
  exact (pow_le_pow_right₀ hu (show i ≤ K+r0 by omega)).trans
    (hd.growth.two_le.trans (h1.trans h2))

lemma blockSize_degree (hd : Transfer.Large K d) (hi : i ≤ 1000) :
    blockSize d i ≤ d := Nat.ceil_le.mpr (power_bound hd hi)

lemma blockSize_gap (hd : Transfer.Large K d) (hi : i < j) :
    10000000*blockSize d i ≤ blockSize d j := by
  have hu := big hd
  have hh := pow_le_pow_right₀ (show 1 ≤ L2 d by linarith only [hu]) (show i+1 ≤ j from hi)
  rw [pow_succ'] at hh
  have ht := mul_le_mul_of_nonneg_right hu (pow_nonneg
    (show 0 ≤ L2 d by linarith only [hu]) i)
  have h : (10000000:ℝ)*blockSize d i ≤ blockSize d j := by
    linarith only [ht,hh,blockSize_high hd i,
      show L2 d^j ≤ (blockSize d j:ℝ) from Nat.le_ceil _,Nat.cast_nonneg (α := ℝ) (blockSize d i)]
  exact_mod_cast h

end LinearArboricity.Terminal.Links
