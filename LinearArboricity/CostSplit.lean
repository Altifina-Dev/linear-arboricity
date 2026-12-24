import LinearArboricity.Experiments

/-! Local lemma budget at one split. The orientation tests may have very
large overlap. Their small individual probabilities compensate for it. -/

open Real

namespace LinearArboricity.Splitting

variable {x : ℝ} {s g : ℕ}

noncomputable def rowLimit (x : ℝ) := exp (4*x^2)
noncomputable def colLimit (x : ℝ) := exp (x^50)
noncomputable def bitCost (x : ℝ) := 2 * exp (-(x^60))
noncomputable def termCost (x : ℝ) := 1 / exp (x^3)
noncomputable def both (s g : ℕ) (x : ℝ) :=
  ((s*g+1 : ℕ) : ℝ)*termCost x + ((s*g+1 : ℕ) : ℝ)*termCost x

theorem col_cost (hx : 16 ≤ x) : colLimit x * bitCost x ≤ termCost x := by
  have hp : 1 ≤ x := by linarith
  have hh : 16*x^50 ≤ x^60 := by
    refine le_trans (mul_le_mul_of_nonneg_right hx (by positivity)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hp (by decide)
  unfold colLimit bitCost termCost
  have h2 := add_one_le_exp 1
  apply le_trans (b := exp (x^50) * (exp 1 * exp (-(x^60))))
  · have : (2 : ℝ) ≤ exp 1 := by linarith
    gcongr
  rw [← exp_add,← exp_add,one_div,← exp_neg,exp_le_exp]
  linarith only [hh,pow_le_pow_right₀ hp (show 3 ≤ 50 by decide),one_le_pow₀ hp (n := 50)]

theorem row_cost (hx : 16 ≤ x) :
    4 * (rowLimit x * exp (x^2) * termCost x) ≤ 1/4 := by
  unfold rowLimit termCost
  rw [le_div_iff₀ (by norm_num)]
  have he : (16 : ℝ) ≤ exp 15 := by linarith only [add_one_le_exp 15]
  rw [show ∀ z : ℝ, 4*z*4=16*z from fun z => by ring]
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
  rw [one_div,← exp_neg,← exp_add,← exp_add,← exp_add,exp_le_one_iff]
  nlinarith only [hx,mul_le_mul_of_nonneg_right hx (sq_nonneg x)]

theorem cost (hx : 16 ≤ x) (hn : ((s*g+1 : ℕ) : ℝ) ≤ exp (x^2)) :
    max (max (termCost x) (termCost x)) (bitCost x) +
      rowLimit x * (both s g x + colLimit x * bitCost x) ≤ 1/4 := by
  have ht := col_cost hx
  have hp : 0 ≤ termCost x := (one_div_pos.mpr (exp_pos _)).le
  have hb : bitCost x ≤ termCost x := by
    refine le_trans (le_mul_of_one_le_left (by unfold bitCost; positivity) ?_) ht
    exact one_le_exp_iff.mpr (by positivity)
  have he : (1:ℝ) ≤ exp (x^2) := one_le_exp_iff.mpr (sq_nonneg _)
  have hr : 1 ≤ rowLimit x := one_le_exp_iff.mpr (by positivity)
  have hr' := zero_le_one.trans hr
  have hc := mul_le_mul_of_nonneg_right hn hp
  have h1 := le_mul_of_one_le_left hp he
  have h2 := le_mul_of_one_le_left (mul_nonneg (exp_pos (x^2)).le hp) hr
  rw [max_self,max_eq_left hb]
  apply le_trans _ (row_cost hx)
  unfold both
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hc hr',
    mul_le_mul_of_nonneg_left (ht.trans h1) hr']

end LinearArboricity.Splitting
