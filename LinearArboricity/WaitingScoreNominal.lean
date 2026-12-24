import LinearArboricity.WaitingScoreRetention

/-! Using d times the expander mass as the nominal link capacity
leaves room for every possible tag placement. The first marking
rule has denominator d³, so the final error estimate is unchanged. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Trace Links Signs Free.Slots Scale

universe u

variable {W U J V : Type u} [Fintype W] [Fintype U]
    {I : Type*} [Fintype I] {D : Input V I U} {P : U → J} {w : J → ℝ}
    {β ε : ℝ} {d K k : ℕ} {z : I → Bool}

lemma block_nominal {w : ℝ} (hd : Transfer.Large K d) (hw : 0 ≤ w) :
    (blockCost (blockSize d 47) d (d*w) : ℝ) ≤ w/d + 2 := by
  have hm := blockSize_degree hd (by decide : 47 ≤ 1000)
  have hw' : 0 ≤ (d:ℝ)*w := by positivity
  have he : (blockSize d 47:ℝ) * (d*w) / ((d^3:ℕ):ℝ) ≤ w/d := by
    have hu : 0 < (d:ℝ) := zero_lt_one.trans_le hd.one
    rw [Nat.cast_pow,div_le_div_iff₀ (by positivity) hu]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hw') hu.le) ?_
    exact le_of_eq (by ring)
  have hx : (blockSize d 47:ℝ) * hubThreshold d / blockSize d 50 ≤ 1 := by
    have hb := (length_estimates hd (by decide : 1 ≤ 50)).2.2
    have hb' : 0 < blockSize d 50 := by omega
    rw [div_le_iff₀ (by positivity),one_mul]
    have hl := blockSize_high hd 47
    have hu : hubThreshold d ≤ Scale.L2 d := by
      have hh := Real.rpow_le_rpow_of_exponent_le hd.growth.log_degree.le (by norm_num : (1:ℝ)/4 ≤ ↑(3:ℕ))
      rw [Real.rpow_natCast] at hh
      exact hh.trans (by linarith only [log_cube hd,pow_nonneg hd.pos.le 3])
    have hn : 0 ≤ Scale.L2 d := by linarith only [big hd]
    refine (mul_le_mul hl hu (by have := hd.pos; unfold hubThreshold; positivity) (by positivity)).trans ?_
    rw [mul_assoc,← pow_succ]
    exact (by linarith only [scale_gap hd (by decide : 48 < 50),
      pow_nonneg hn 48] : 2*Scale.L2 d^48 ≤ Scale.L2 d^50).trans (Nat.le_ceil _)
  have hh : ⌈(blockSize d 47:ℝ) * hubThreshold d / blockSize d 50⌉₊ ≤ 1 :=
    Nat.ceil_le.mpr (by simpa only [Nat.cast_one] using hx)
  have hl := Nat.ceil_lt_add_one
    (show 0 ≤ (blockSize d 47:ℝ) * (d*w) / ((d^3:ℕ):ℝ) by positivity)
  rw [blockCost,Links.fee,Nat.cast_add]
  linarith only [hl,he,show (↑⌈(blockSize d 47:ℝ)*hubThreshold d/blockSize d 50⌉₊:ℝ) ≤ 1 by
    exact_mod_cast hh]

lemma sum_nominal {w : ℝ} (hd : Transfer.Large K d) (hk : Fintype.card W ≤ d)
    (hw : (d:ℝ) ≤ L2 d ^ 24 * w) :
    (sumCost W (blockSize d 47) d (d*w) : ℝ) ≤ w/(L2 d ^ 21) := by
  have hp : 0 < L2 d := by linarith only [big hd]
  have hh : 0 < (d:ℝ) := zero_lt_one.trans_le hd.one
  have hw' : 0 < w := pos_of_mul_pos_right (hh.trans_le hw) (by positivity)
  have hlo : 1 ≤ L2 d ^ 24 := one_le_pow₀ (by linarith only [big hd])
  rw [sumCost,Nat.cast_mul]
  have he := mul_le_mul (blocks_estimate hd hk) (block_nominal hd hw'.le)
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

theorem Fees.local_nominal (h : Fees W D P (fun j => d*w j) (blockSize d 47) d β ε z)
    (hd : Transfer.Large K d) {u : U} (hw : 0 ≤ w (P u)) :
    (charge D.node D.side z u : ℝ) ≤ 8*max 1 (w (P u)/d) := by
  refine le_trans (Int.cast_le.mpr (h.each u)) ?_
  push_cast
  linarith only [block_nominal hd hw, le_max_left (1:ℝ) (w (P u)/d),
    le_max_right (1:ℝ) (w (P u)/d)]

theorem Fees.total_nominal (h : Fees W D P (fun j => d*w j) (blockSize d 47) d β ε z)
    (hd : Transfer.Large K d) {j : J} (hw : (d:ℝ) ≤ L2 d ^ 24 * w j)
    (hp : β ≤ 1/L2 d^100) (he : ε ≤ d/L2 d^100)
    (hk : Fintype.card W ≤ d) (hn : (univ.filter fun u => P u = j).card ≤ d) :
    (D.sideLoss P z j : ℝ) ≤ 2/L2 d^20*w j := by
  have hh : 0 < L2 d := by linarith only [big hd]
  have hw' : 0 < w j := pos_of_mul_pos_right
    ((zero_lt_one.trans_le hd.one).trans_le hw) (by positivity)
  refine (h.total j).trans ?_
  rw [family_size]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (sum_nominal hd hk hw) (by norm_num))
    (mul_le_mul_of_nonneg_left (permission_allowance hd hw hp he hn) (by norm_num))) ?_
  rw [show (21:ℕ) = 20+1 by decide,pow_succ]
  field_simp
  nlinarith only [big hd,hw']

end LinearArboricity.Terminal.Project
