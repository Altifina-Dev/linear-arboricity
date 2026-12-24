import LinearArboricity.WaitingBlocks

/-! A block of at most ceiling Λ₂^47 hubs costs at most two plus
mass over degree. The aggregate for small expanders is absorbed
by their terminal side-difference allowance. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Trace Links Signs Free.Slots Scale

universe u

variable {W : Type u} [Fintype W] {K d : ℕ} {w : ℝ}

lemma blocks_estimate (hd : Transfer.Large K d) (hk : Fintype.card W ≤ d) :
    (Fintype.card (Blocks W (blockSize d 47)):ℝ) * L2 d ^ 47 ≤ 2*d := by
  let m := blockSize d 47
  have hm : m ≤ d := blockSize_degree hd (by decide)
  have he : Fintype.card (Blocks W m) * m ≤ 2*d := by
    rw [Fintype.card_fin,Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self (Fintype.card W) m
    omega
  exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)).trans
    (by exact_mod_cast he)

lemma total_estimate (hd : Transfer.Large K d) (hk : Fintype.card W ≤ d)
    (hw : (d:ℝ) ≤ L2 d ^ 24 * w) :
    (sumCost W (blockSize d 47) d w : ℝ) ≤ w/(L2 d ^ 21) := by
  have hp : 0 < L2 d := by linarith only [big hd]
  have hh : 0 < (d:ℝ) := zero_lt_one.trans_le hd.one
  have hw' : 0 < w := pos_of_mul_pos_right (hh.trans_le hw) (by positivity)
  have hlo : 1 ≤ L2 d ^ 24 := one_le_pow₀ (by linarith only [big hd])
  rw [sumCost,Nat.cast_mul]
  have he := mul_le_mul (blocks_estimate hd hk) (block_small hd hw'.le)
    (Nat.cast_nonneg _) (by positivity)
  have hu : 2*d*(w/d+2) ≤ 6*L2 d ^ 24*w := by
    have h' : (d:ℝ)*(w/d) = w := by field_simp
    linarith only [h',hw,le_mul_of_one_le_left hw'.le hlo]
  have hz : 6*L2 d^24 ≤ L2 d^26 := by
    linarith only [scale_gap hd (by decide : 24 < 26),pow_nonneg hp.le 24]
  have hb := he.trans (hu.trans (mul_le_mul_of_nonneg_right hz hw'.le))
  apply le_of_mul_le_mul_right _ (show 0 < L2 d ^ 47 by positivity)
  have heq : w / L2 d ^ 21 * L2 d ^ 47 = L2 d ^ 26 * w := by
    rw [show (47:ℕ) = 21+26 by decide,pow_add,← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_comm]
  rw [heq]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hb

end LinearArboricity.Terminal.Project
