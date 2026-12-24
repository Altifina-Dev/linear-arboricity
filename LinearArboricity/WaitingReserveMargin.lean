import LinearArboricity.WaitingReservePathBudget
import LinearArboricity.WaitingHalving

/-! Initial and residual margins for the exit score. The initial
margin is twice the group cost times the final demand. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores

variable {d n m c K : ℕ} {a η w x y : ℝ}

noncomputable def demand (d : ℕ) := (d:ℝ) / L2 d ^ 126
noncomputable def margin (d c : ℕ) := 2*c*demand d

lemma demand_lower (h : Pool.Large d) (hd : Transfer.Large K d) :
    Scores.unit d ^ 90 ≤ demand d := by
  refine le_trans (pow_le_pow_right₀ (unit_one hd) (by decide : 90 ≤ 99)) ?_
  unfold demand
  rw [le_div_iff₀ (pow_pos h.regular.pos _)]
  refine (mul_le_mul_of_nonneg_left (degree_bound hd (by decide : 126 ≤ 1000))
    (pow_nonneg (unit_pos hd).le _)).trans_eq ?_
  rw [← pow_succ,unit_eq]

lemma margin_mean (h : Pool.Large d) (hc : 1 ≤ c) (hη : 80 ≤ η*L2 d)
    (hw : (d:ℝ)/L2 d^24 ≤ w) (hm : 0 < (m:ℝ)) (hm' : (m:ℝ) ≤ L2 d)
    (hx : η/20*c*w ≤ x) :
    demand d ≤ activation d / m * x - margin d c := by
  have hp := h.regular.pos
  have hd := h.regular.dpos
  have hk : (1:ℝ) ≤ c := by exact_mod_cast hc
  have he : 80/L2 d ≤ η := (div_le_iff₀ hp).mpr hη
  have hη' : 0 ≤ η := (by positivity : 0 ≤ 80/L2 d).trans he
  have hy : 80/L2 d/20*c*(d/L2 d^24) ≤ x :=
    (mul_le_mul (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right he (by norm_num)) (Nat.cast_nonneg _))
      hw (by positivity) (by positivity)).trans hx
  have hu : 4*c*demand d ≤ activation d / m * x := by
    refine le_trans ?_ (mul_le_mul
      (div_le_div_of_nonneg_left (show 0 ≤ activation d by unfold activation; positivity) hm hm')
      hy (by positivity) (by unfold activation; positivity))
    unfold demand activation
    field_simp
    norm_num
  have ht := le_mul_of_one_le_left (show 0 ≤ demand d by unfold demand; positivity) hk
  unfold margin
  linarith only [hu,ht,show 0 ≤ demand d by unfold demand; positivity]

lemma margin_two (h : Pool.Large d) (hd : Transfer.Large K d) (hc : 0 < c)
    (hx : margin d c ≤ x) (hh : Halving c x ((d:ℝ)^(0.9:ℝ)) 2 y) :
    demand d ≤ y := by
  have hp : (0:ℝ) < c := Nat.cast_pos.mpr hc
  have he := (abs_le.mp (hh.error hp (by positivity))).1
  have hu := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2/(c:ℝ) by positivity)
  have heq : 2/(c:ℝ)*margin d c = 4*demand d := by unfold margin; field_simp; ring
  rw [heq] at hu
  rw [← unit_ninety] at he
  linarith only [hu,he,demand_lower h hd,pow_nonneg (unit_pos hd).le 90]

end LinearArboricity.Terminal.Project
