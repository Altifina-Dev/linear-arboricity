import LinearArboricity.WaitingScoreScale

/-! Two families of rows. The score row is independent of the order
of any particular expander. A side row scales proportionally to the
order of its large expander. -/

open Real Finset
open scoped Classical

namespace LinearArboricity.Terminal.Scores
open Fragments TagTest Project Links Scale

variable {K d i : ℕ} {r a b w : ℝ}

structure Row (d : ℕ) (r a b H t : ℝ) : Prop where
  nonneg : 0 ≤ t
  tail : H + t^2/8*(a*r) ≤ t*b
  lower : unit d ^ 20 ≤ H
  width : 4*(1 + 2*r*allowance d) ≤ H

lemma small (h : Transfer.Large K d) (hr : 0 ≤ r) (hr' : r ≤ unit d ^ 102)
    (ha : a ≤ unit d ^ 3) (hb : unit d ^ 90 ≤ b) :
    Row d r a b (unit d ^ 20) (1/unit d^20) := by
  have hp := unit_pos h
  have ht := unit_big h
  refine ⟨by positivity,?_,le_rfl,?_⟩
  · have hh := mul_le_mul ha hr' hr (by positivity)
    have he : unit d ^ 20 ≤ unit d ^ 65 := pow_le_pow_right₀ (unit_one h) (by decide)
    calc
      _ ≤ unit d ^ 20 + (1/unit d^20)^2/8 * (unit d ^ 3 * unit d ^ 102) := by exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))
      _ = unit d ^ 20 + unit d ^ 65 / 8 := by field_simp
      _ ≤ unit d ^ 70 := by linarith only [he,unit_gap h 65 70 (by decide),pow_nonneg hp.le 65]
      _ = 1/unit d^20 * unit d^90 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  · have hh : r ≤ (d:ℝ)^10 := by
      rw [← unit_eq d,← pow_mul]
      exact hr'.trans (pow_le_pow_right₀ (unit_one h) (by decide))
    have ht' : r*allowance d ≤ 1 := by
      have := h.cover.pos
      rw [allowance,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
      exact hh
    have hu := pow_le_pow_right₀ (unit_one h) (by decide : 1 ≤ 20)
    rw [pow_one] at hu
    linarith only [ht,ht',hu]

lemma large (h : Transfer.Large K d) (hw : unit d ^ 300 ≤ w)
    (hr : r ≤ 4*w) (hb : w/unit d ^ 125 ≤ b) :
    Row d r 2 b (w/unit d ^ 251) (1/(4*unit d ^ 125)) := by
  have hp := unit_pos h
  have ht := unit_big h
  have hw' : 0 < w := (pow_pos hp _).trans_le hw
  have he : unit d ^ 20 ≤ w/unit d ^ 251 := by
    rw [le_div_iff₀ (by positivity),← pow_add]
    exact (pow_le_pow_right₀ (unit_one h) (by decide : 20+251 ≤ 300)).trans hw
  refine ⟨by positivity,?_,he,?_⟩
  · calc
      _ ≤ w/unit d ^ 251 + (1/(4*unit d^125))^2/8*(2*(4*w)) := by gcongr
      _ ≤ 1/(4*unit d^125)*(w/unit d^125) := by
        field_simp
        nlinarith only [ht,hw']
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  · have hh : 64*w*allowance d ≤ w/unit d ^ 251 := by
      unfold allowance
      rw [← unit_eq d,← pow_mul]
      field_simp
      norm_num
      linarith only [unit_gap h 251 1000 (by decide),pow_nonneg hp.le 251]
    have hu := pow_le_pow_right₀ (unit_one h) (by decide : 1 ≤ 20)
    rw [pow_one] at hu
    have ht' : 0 ≤ allowance d := by unfold allowance; positivity
    linarith only [mul_le_mul_of_nonneg_right hr ht',hu,ht,hh,he]

end LinearArboricity.Terminal.Scores
