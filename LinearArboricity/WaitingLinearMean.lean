import LinearArboricity.WaitingLinear

/-! Fair signs have zero mean, and the sharp finite-product bound gives
the stated linear tail. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.TagTest
open Sampling LocalLemma

variable {V J : Type*} [Fintype V] [Fintype J] {m : V → J → ℕ} {c : V → J → ℝ}
    {k b u A : ℝ} {g : V → ℝ}

lemma sign_mean (j : J) :
    mean (weight (fun _ : J => coin (1/2))) (fun x => sign (x j)) = 0 := by
  rw [mean_coordinate (p := fun _ : J => coin (1/2)) (fun _ => coin_sum _) j sign]
  norm_num [mean, coin, sign]

omit [Fintype V] in
lemma delta_mean (c : V → J → ℝ) (v : V) :
    mean (weight (fun _ : J => coin (1/2))) (fun x => delta c x v) = 0 := by
  unfold delta
  rw [Cut.mean_sum]
  exact sum_eq_zero fun j _ => by rw [mul_mean, sign_mean, mul_zero]

omit [Fintype V] in
lemma inc_mean (c : V → J → ℝ) (k : ℝ) (v : V) :
    mean (weight (fun _ : J => coin (1/2))) (fun x => inc c k x v) = 0 := by
  unfold inc
  simp only [div_eq_mul_inv (delta c _ v)]
  rw [mean_mul, delta_mean, zero_mul]

lemma linear_mean (c : V → J → ℝ) (k : ℝ) (g : V → ℝ) :
    mean (weight (fun _ : J => coin (1/2))) (fun x => ∑ v, g v * inc c k x v) = 0 := by
  rw [Cut.mean_sum]
  exact sum_eq_zero fun v _ => by rw [mul_mean, inc_mean, mul_zero]

theorem Data.linear_tail (d : Data m c k b) (hu : 0 ≤ u) (ha : 0 < A)
    (hg : ∑ v, g v ^ 2 ≤ A) :
    mean (weight (fun _ : J => coin (1/2)))
      (fun x => if u < |∑ v, g v * inc c k x v| then 1 else 0) ≤
        2 * exp (-(k*u^2/(b*A))) := by
  have hp := d.pos
  have hb := d.bound
  let t := 2*k*u/(b*A)
  have he : k*u^2/(b*A) + t^2/8*(∑ j, influence m k g j^2) ≤ t*u := by
    have hh := (d.variance g).trans (mul_le_mul_of_nonneg_left hg (by positivity))
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))) ?_
    unfold t
    exact le_of_eq (by field_simp; ring)
  refine hoeffding_tail (fun _ => coin_pos (by norm_num) (by norm_num))
    (fun _ => coin_sum _) (fun x y h => by rw [show x = y from funext (fun j => h j (mem_univ _))])
    (d.change g) (show 0 ≤ t by unfold t; positivity) he _ ?_
  intro x hx
  rw [linear_mean, sub_zero]
  exact le_of_lt hx

end LinearArboricity.TagTest
