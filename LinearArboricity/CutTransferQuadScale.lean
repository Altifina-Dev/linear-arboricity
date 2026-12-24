import LinearArboricity.CutTransferZoneFill

/-! Scale comparisons for the switch cycles. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] [Nonempty U] {E : U → U → Prop}
    {ζ t : ℝ} {w : I → ℕ} {S : I → Finset U}

namespace ArcHypotheses

variable (h : ArcHypotheses E ζ t)
include h

theorem cycle_radius :
    ∃ r : ℕ, Fintype.card U < 2 ^ r ∧ (4*r+4 : ℝ) ≤ 100 * log (Fintype.card U) := by
  let n : ℝ := Fintype.card U
  have hp : 0 < n := by unfold n; positivity
  have hn : 2 ≤ n := (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2)
    (one_le_pow₀ h.one)).trans h.lower_order
  have ht : 1/2 ≤ log 2 := by
    exact (by norm_num : (1:ℝ)/2 ≤ 1 - (2:ℝ)⁻¹).trans
      (one_sub_inv_le_log_of_pos (by norm_num))
  have hl := ht.trans (log_le_log (by norm_num) hn)
  let r := ⌈3 * log n⌉₊
  refine ⟨r, ?_, ?_⟩
  · have hh : n < (2:ℝ)^r := by
      rw [← Real.log_lt_log_iff hp (by positivity), Real.log_pow]
      linarith only [hl, Nat.le_ceil (3*log n), mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r)]
    unfold n at hh
    exact_mod_cast hh
  · have hh : (r:ℝ) < 3*log n + 1 := Nat.ceil_lt_add_one (by linarith only [hl])
    change 4*(r:ℝ)+4 ≤ 100*log n
    linarith only [hh,hl]

theorem switch_width :
    (Fintype.card U : ℝ)/(2*ζ^24) ≤ widthAt (Fintype.card U) ζ 24 := by
  have hp := h.pos
  have hn : 2 * ζ^24 ≤ (Fintype.card U : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 24 ≤ 40))
      (by norm_num : (0:ℝ) ≤ 2)).trans h.lower_order
  have hl : 2 ≤ (Fintype.card U : ℝ) / ζ^24 := (le_div_iff₀ (by positivity)).mpr hn
  unfold widthAt
  rw [mul_comm, ← div_div]
  linarith only [hl,Nat.lt_floor_add_one ((Fintype.card U : ℝ)/ζ^24)]

theorem switch_budget (hm : Mixing ζ) {k r : ℕ}
    (hk : k ≤ widthAt (Fintype.card U) ζ 40)
    (hr : (4*r+4 : ℝ) ≤ 100 * log (Fintype.card U)) :
    16 * (k * (4*r+4)) ≤ widthAt (Fintype.card U) ζ 24 := by
  have hp := h.pos
  have hn : (0:ℝ) < Fintype.card U := by positivity
  have hh : (k : ℝ) ≤ (Fintype.card U : ℝ) / ζ^40 :=
    (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
  have he : (4*r+4 : ℝ) ≤ 100*ζ := hr.trans (by linarith only [h.order])
  have hx : 3200 ≤ ζ^15 :=
    (by linarith only [hm.large] : 3200 ≤ ζ).trans (le_self_pow₀ h.one (by decide))
  have hu : 16 * ((k:ℝ) * (4*r+4)) ≤ widthAt (Fintype.card U) ζ 24 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hh he (by positivity) (by positivity)) (by norm_num)) ?_
    refine le_trans ?_ h.switch_width
    field_simp
    linarith only [hx]
  exact_mod_cast hu

theorem switch_degree (hm : Mixing ζ) :
    1000 ≤ widthAt (Fintype.card U) ζ 24 / (Fintype.card U : ℝ) * t := by
  have hp := h.pos
  have ht := h.start.matrix.time
  have hn : (0:ℝ) < Fintype.card U := by positivity
  have hh : 2000 * ζ^24 ≤ t := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith only [hm.large] : 2000 ≤ ζ)
      (pow_nonneg hp.le _)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h.one (by decide : 24+1 ≤ 6000)).trans h.size
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h.switch_width hn.le) ht.le)
  field_simp
  linarith only [hh]

end ArcHypotheses
end LinearArboricity.Cut
