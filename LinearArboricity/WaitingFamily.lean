import LinearArboricity.WaitingPair

/-! Second-moment and bounded-difference estimates for a family of
expanders. The cap per vertex is independent of family size. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.TagTest
open Sampling LocalLemma

variable {V J : Type*} [Fintype V] [Fintype J] {m : V → J → ℕ} {c : V → J → ℝ}
    {k b r W : ℝ} {x y : J → Bool}

structure Family (m : V → J → ℕ) (c : V → J → ℝ) (k b r W : ℝ) : Prop where
  data : Data m c k (b*r)
  each : ∀ v j, (m v j : ℝ) ≤ b
  size : ∑ v, ∑ j, (m v j : ℝ) ≤ 4*k*W
  bound : 0 < b
  number : 0 < r
  total : 0 < W

noncomputable def energy (c : V → J → ℝ) (k : ℝ) (x : J → Bool) :=
  ∑ v, inc c k x v ^ 2

noncomputable def cost (m : V → J → ℕ) (k : ℝ) (j : J) :=
  ∑ v, 2 * (m v j : ℝ) / k

lemma Family.variance (f : Family m c k b r W) (v : V) :
    mean (weight (fun _ : J => coin (1/2))) (fun x => inc c k x v ^ 2) ≤
      b * (∑ j, (m v j : ℝ)) / (2*k)^2 := by
  have he (x : J → Bool) : inc c k x v ^ 2 = delta c x v * delta c x v * ((2*k)^2)⁻¹ := by
    rw [inc, div_pow, sq (delta _ _ _), div_eq_mul_inv]
  simp_rw [he]
  rw [mean_mul, delta_cross, ← div_eq_mul_inv, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (sq_nonneg _)
  have hc := f.data.coeff v j
  rw [← sq, ← sq_abs, sq]
  exact mul_le_mul (hc.trans (f.each v j)) hc (abs_nonneg _) f.bound.le

lemma Family.mean (f : Family m c k b r W) :
    LocalLemma.mean (weight (fun _ : J => coin (1/2))) (energy c k) ≤ b*W/k := by
  have hp := f.data.pos
  have hb := f.bound
  unfold energy
  rw [Cut.mean_sum]
  refine (sum_le_sum (s := univ) (fun v _ => f.variance v)).trans ?_
  rw [← Body.sum_div, ← mul_sum]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left f.size hb.le)
    (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp; ring)

lemma Family.change (f : Family m c k b r W) :
    Changes (energy c k) univ (cost m k) := by
  intro j _ x y h
  have hp := f.data.pos
  unfold energy cost
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [inc, inc, div_pow, div_pow, ← sub_div, sq_sub_sq, abs_div,
    abs_of_pos (by positivity : 0 < (2*k)^2), abs_mul, div_le_div_iff₀ (by positivity) hp]
  have hu : |delta c x v + delta c y v| ≤ 4*k :=
    (abs_add_le _ _).trans (by linarith only [f.data.absolute v x, f.data.absolute v y])
  have hh := mul_le_mul hu (f.data.diff v h) (abs_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh hp.le]

lemma Family.cost_sum (f : Family m c k b r W) :
    ∑ j, cost m k j ≤ 8*W := by
  have hp := f.data.pos
  unfold cost
  rw [sum_comm]
  simp_rw [← Body.sum_div, ← mul_sum]
  rw [div_le_iff₀ hp]
  linarith only [f.size]

lemma Family.squares (f : Family m c k b r W) :
    ∑ j, cost m k j ^ 2 ≤ 16*b*r*W/k := by
  have hp := f.data.pos
  have hb := f.bound
  have hr := f.number
  have he (j) : cost m k j ≤ 2*b*r/k := by
    rw [cost, ← Body.sum_div, ← mul_sum]
    exact div_le_div_of_nonneg_right (by linarith only [f.data.cols j]) hp.le
  have hh (j) : cost m k j^2 ≤ 2*b*r/k * cost m k j := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (he j) (sum_nonneg fun _ _ => by positivity)
  refine (sum_le_sum (s := univ) (fun j _ => hh j)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left f.cost_sum (by positivity)).trans ?_
  exact le_of_eq (by ring)

end LinearArboricity.TagTest
