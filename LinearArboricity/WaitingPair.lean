import LinearArboricity.WaitingLinearMean

/-! Pair increments. The drift is exactly the sum of products of the
coefficients of the signs shared by the two rows. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.TagTest
open Sampling LocalLemma

variable {V J : Type*} [Fintype V] [Fintype J] {m : V → J → ℕ} {c : V → J → ℝ}
    {k b : ℝ} {x y : J → Bool}

lemma mean_cross (i j : J) :
    mean (weight (fun _ : J => coin (1/2))) (fun x => sign (x i) * sign (x j)) =
      if i = j then 1 else 0 := by
  split
  · rename_i h
    subst j
    rw [mean_coordinate (p := fun _ : J => coin (1/2)) (fun _ => coin_sum _) i
      (fun a => sign a * sign a)]
    norm_num [mean, coin, sign]
  · rename_i h
    rw [Cycles.Ranks.mean_pair (p := fun _ : J => coin (1/2)) (fun _ => coin_sum _) h
      (fun a b => sign a * sign b)]
    norm_num [mean, coin, sign]

omit [Fintype V] in
lemma delta_cross (c : V → J → ℝ) (u v : V) :
    mean (weight (fun _ : J => coin (1/2))) (fun x => delta c x u * delta c x v) =
      ∑ j, c u j * c v j := by
  unfold delta
  simp only [sum_mul, mul_sum]
  rw [Cut.mean_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Cut.mean_sum, sum_eq_single i]
  · simp_rw [mul_mul_mul_comm (c u i) _ (c v i)]
    rw [mul_mean, mean_cross, if_pos rfl, mul_one]
  · intro j _ hj
    simp_rw [mul_mul_mul_comm (c u j) _ (c v i)]
    rw [mul_mean, mean_cross, if_neg hj, mul_zero]
  · simp

noncomputable def pair (c : V → J → ℝ) (k : ℝ) (u v : V) (x : J → Bool) :=
  delta c x u * delta c x v / (4*k)

noncomputable def drift (c : V → J → ℝ) (k : ℝ) (u v : V) :=
  (∑ j, c u j * c v j) / (4*k)

omit [Fintype V] in
lemma pair_mean (c : V → J → ℝ) (k : ℝ) (u v : V) :
    mean (weight (fun _ : J => coin (1/2))) (pair c k u v) = drift c k u v := by
  unfold pair drift
  simp only [div_eq_mul_inv _ (4*k)]
  rw [mean_mul, delta_cross]

lemma Data.drift_sum (d : Data m c k b) (u : V) :
    ∑ v, |drift c k u v| ≤ b/2 := by
  have hp := d.pos
  have hb := d.bound
  unfold drift
  simp only [abs_div, abs_of_pos (by positivity : 0 < 4*k)]
  rw [← Body.sum_div, div_le_iff₀ (by positivity)]
  have he (v : V) : |∑ j, c u j * c v j| ≤ ∑ j, (m u j : ℝ) * m v j := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (d.coeff u j) (d.coeff v j) (abs_nonneg _) (Nat.cast_nonneg _)
  refine (sum_le_sum (s := univ) (fun v _ => he v)).trans ?_
  rw [sum_comm]
  have hu (j : J) : ∑ v, (m u j : ℝ) * m v j ≤ m u j * b := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (d.cols j) (Nat.cast_nonneg _)
  refine (sum_le_sum (s := univ) (fun j _ => hu j)).trans ?_
  rw [← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (d.rows u) hb.le]

lemma Data.absolute (d : Data m c k b) (v : V) (x : J → Bool) :
    |delta c x v| ≤ 2*k := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (d.rows v))
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, show |sign (x j)| = 1 by unfold sign; split <;> norm_num, mul_one]
  exact d.coeff v j

lemma Data.pair_change (d : Data m c k b) (u v : V) {j : J}
    (h : ∀ i, i ≠ j → x i = y i) :
    |pair c k u v x - pair c k u v y| ≤ (m u j : ℝ) + m v j := by
  have hp := d.pos
  unfold pair
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 4*k), div_le_iff₀ (by positivity)]
  have he : delta c x u * delta c x v - delta c y u * delta c y v =
      (delta c x u - delta c y u) * delta c x v +
      delta c y u * (delta c x v - delta c y v) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith only [mul_le_mul (d.diff u h) (d.absolute v x) (abs_nonneg _) (by positivity),
    mul_le_mul (d.absolute u y) (d.diff v h) (abs_nonneg _) (by positivity)]

end LinearArboricity.TagTest
