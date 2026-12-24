import LinearArboricity.WaitingBlocksTerminal

/-! Global and local active-tag error estimates for the final split.
The aggregate is at most twice Λ₂⁻²⁰ times the expander mass. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Trace Links Signs Free.Slots Scale

universe u

variable {W U J V : Type u} [Fintype W] [Fintype U]
    {I : Type*} [Fintype I] {D : Input V I U} {P : U → J} {w : J → ℝ}
    {β ε : ℝ} {d K k : ℕ} {z : I → Bool}

lemma family_size (P : U → J) (j : J) :
    (family P j).card = (univ.filter fun v => P v = j).card :=
  card_image_of_injective _ (Option.some_injective _)

lemma permission_allowance {w : ℝ} {n : ℕ} (hd : Transfer.Large K d)
    (hw : (d:ℝ) ≤ L2 d ^ 24 * w)
    (hp : β ≤ 1/L2 d^100) (he : ε ≤ d/L2 d^100) (hn : n ≤ d) :
    3*β*n + ε ≤ w/L2 d^21 := by
  have hh : 0 < L2 d := by linarith only [big hd]
  have hw' : 0 < w := pos_of_mul_pos_right
    ((zero_lt_one.trans_le hd.one).trans_le hw) (by positivity)
  have he' : (n:ℝ) ≤ d := Nat.cast_le.mpr hn
  calc
    _ ≤ 3*(1/L2 d^100)*d + d/L2 d^100 :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num))
        he' (by positivity) (by positivity)) he
    _ = (4*d)/L2 d^100 := by ring
    _ ≤ w/L2 d^21 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hs : 4*L2 d^45 ≤ L2 d^100 := by
        linarith only [pow_nonneg hh.le 45,scale_gap hd (by decide : 45 < 100)]
      calc
        _ ≤ 4 * (L2 d^24 * w) * L2 d^21 := by gcongr
        _ = w * (4*L2 d^45) := by rw [show (45:ℕ) = 24+21 by decide,pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs hw'.le

theorem Fees.small (h : Fees W D P w (blockSize d 47) d β ε z)
    (hd : Transfer.Large K d) {u : U} (hw : 0 ≤ w (P u)) :
    (charge D.node D.side z u : ℝ) ≤ 8*max 1 (w (P u)/d) := by
  refine le_trans (Int.cast_le.mpr (h.each u)) ?_
  push_cast
  linarith only [block_small hd hw, le_max_left (1:ℝ) (w (P u)/d),
    le_max_right (1:ℝ) (w (P u)/d)]

theorem Fees.aggregate (h : Fees W D P w (blockSize d 47) d β ε z)
    (hd : Transfer.Large K d) {j : J} (hw : (d:ℝ) ≤ L2 d ^ 24 * w j)
    (hp : β ≤ 1/L2 d^100) (he : ε ≤ d/L2 d^100)
    (hk : Fintype.card W ≤ d) (hn : (univ.filter fun u => P u = j).card ≤ d) :
    (D.sideLoss P z j : ℝ) ≤ 2/L2 d^20*w j := by
  have hh : 0 < L2 d := by linarith only [big hd]
  have hw' : 0 < w j := pos_of_mul_pos_right
    ((zero_lt_one.trans_le hd.one).trans_le hw) (by positivity)
  refine (h.total j).trans ?_
  rw [family_size]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (total_estimate hd hk hw) (by norm_num))
    (mul_le_mul_of_nonneg_left (permission_allowance hd hw hp he hn) (by norm_num))) ?_
  rw [show (21:ℕ) = 20+1 by decide,pow_succ]
  field_simp
  nlinarith only [big hd,hw']

end LinearArboricity.Terminal.Project
