import LinearArboricity.WaitingLinkBudget

/-! Fragment sizes and window inequalities at the rounded scales. -/

open Real

namespace LinearArboricity.Terminal.Links
open Scale Transfer

variable {K d i j : ℕ}

lemma links_size (hd : Transfer.Large K d) :
    let b := blockSize d 100
    let n := blockSize d 50
    2*b^2+2+12*n ≤ 16*b^2 ∧ 2*(4+30*n)+1 ≤ 70*n ∧
      2*(2*b^2+2+12*n + (2*(4+30*n)+1)*2) ≤ 312*b^2 := by
  dsimp only
  have hn := (length_estimates hd (by decide : 1 ≤ 50)).2.2
  have hs := blockSize_gap hd (by decide : 50 < 100)
  have he : blockSize d 100 ≤ blockSize d 100^2 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < blockSize d 100) (by decide : 1 ≤ 2)
  omega

lemma scale_gap (hd : Transfer.Large K d) (hi : i < j) : 1000000 * L2 d ^ i ≤ L2 d ^ j := by
  have hu := big hd
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith only [hu] : 1 ≤ L2 d) hi)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith only [hu]) (pow_nonneg (by linarith only [hu]) _)

lemma blockSize_square (hd : Transfer.Large K d) (i : ℕ) :
    (blockSize d i:ℝ)^2 ≤ 4*L2 d^(i*2) := by
  rw [pow_mul]
  simpa only [mul_pow,show (2:ℝ)^2 = 4 by norm_num] using
    pow_le_pow_left₀ (Nat.cast_nonneg _) (blockSize_high hd i) 2

lemma trace_length (hd : Transfer.Large K d) :
    (⌈(log d)^3⌉₊:ℝ) ≤ L2 d := by
  have hh := Nat.ceil_lt_add_one (pow_nonneg hd.pos.le 3)
  linarith only [hh,log_cube hd,one_le_pow₀ hd.growth.log_degree.le (n := 3)]

lemma links_tag (hd : Transfer.Large K d) :
    let b := blockSize d 100
    let n := blockSize d 50
    (2*(2*(b:ℝ)^2+2+12*n + (2*(4+30*(n:ℝ))+1)*2)) ≤ L2 d^600 := by
  dsimp only
  have hh := (Nat.cast_le (α := ℝ)).mpr (links_size hd).2.2
  push_cast at hh
  have he := blockSize_square hd 100
  have hg := scale_gap hd (by decide : 100*2 < 600)
  have hp := pow_nonneg (by linarith only [big hd] : 0 ≤ L2 d) (100*2)
  linarith only [hh,he,hg,hp]

lemma links_long (hd : Transfer.Large K d) :
    100*(3*⌈(log d)^3⌉₊*(2*blockSize d 100^2+2+12*blockSize d 50)) ≤ blockSize d 500 := by
  have ha := mul_le_mul (trace_length hd) (blockSize_square hd 100)
    (sq_nonneg _) (by linarith only [big hd])
  rw [mul_left_comm,← pow_succ'] at ha
  have hb := scale_gap hd (by decide : 100*2+1 < 500)
  have hc : L2 d^500 ≤ blockSize d 500 := Nat.le_ceil _
  have he : (100:ℝ)*(3*⌈(log d)^3⌉₊*(16*(blockSize d 100:ℝ)^2)) ≤ blockSize d 500 := by
    linarith only [ha,hb,hc,Nat.cast_nonneg (α := ℝ) (blockSize d 500)]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (links_size hd).1))
    (by exact_mod_cast he)

lemma links_short (hd : Transfer.Large K d) :
    100*(3*⌈(log d)^3⌉₊*(2*(4+30*blockSize d 50)+1)) ≤ blockSize d 100 := by
  have ha := mul_le_mul (trace_length hd) (blockSize_high hd 50)
    (Nat.cast_nonneg _) (by linarith only [big hd])
  rw [mul_left_comm,← pow_succ'] at ha
  have hb := scale_gap hd (by decide : 50+1 < 100)
  have hc : L2 d^100 ≤ blockSize d 100 := Nat.le_ceil _
  have he : (100:ℝ)*(3*⌈(log d)^3⌉₊*(70*(blockSize d 50:ℝ))) ≤ blockSize d 100 := by
    linarith only [ha,hb,hc,Nat.cast_nonneg (α := ℝ) (blockSize d 100)]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (links_size hd).2.1))
    (by exact_mod_cast he)

end LinearArboricity.Terminal.Links
