import LinearArboricity.WaitingFamily

/-! Probability of a large family increment. The conclusion needs only
the multiplicity budgets, so it also applies to disconnected families. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.TagTest
open Sampling LocalLemma

variable {V J : Type*} [Fintype V] [Fintype J] {m : V → J → ℕ} {c : V → J → ℝ}
    {k b r W : ℝ}

theorem Family.tail (f : Family m c k b r W) (hk : 1 ≤ k) :
    LocalLemma.mean (weight (fun _ : J => coin (1/2)))
      (fun x => if 2*b*W*k^(-(3 : ℝ)/4) < energy c k x then 1 else 0) ≤
        2 * exp (-(b*W/(8*r*√k))) := by
  have hp := f.data.pos
  have hb := f.bound
  have hr := f.number
  have hw := f.total
  let z := k ^ ((1 : ℝ)/4)
  have hz : 1 ≤ z := Real.one_le_rpow hk (by norm_num)
  have hz' := zero_lt_one.trans_le hz
  have hs : √k = z^2 := by
    unfold z
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le]
    norm_num
  have he : k ^ (-(3 : ℝ)/4) = z/k := by
    unfold z
    rw [show -(3 : ℝ)/4 = 1/4 - 1 by norm_num, Real.rpow_sub_one hp.ne']
  have hu : z^4 = k := by
    unfold z
    rw [← Real.rpow_mul_natCast hp.le, show (1 : ℝ)/4 * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
  let t := z/(4*r)
  have hq : b*W/(8*r*√k) + t^2/8*(∑ j, cost m k j^2) ≤ t*(b*W*z/k) := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      f.squares (by positivity))) ?_
    unfold t
    rw [hs, ← hu]
    exact le_of_eq (by field_simp; ring)
  refine hoeffding_tail (fun _ => coin_pos (by norm_num) (by norm_num))
    (fun _ => coin_sum _) (fun x y h => by rw [show x = y from funext (fun j => h j (mem_univ _))])
    f.change (show 0 ≤ t by unfold t; positivity) hq _ ?_
  intro x hx
  refine le_trans ?_ (le_abs_self _)
  rw [he, ← mul_div_assoc, show 2*b*W*z/k = 2*(b*W*z/k) by ring] at hx
  have hh : b*W/k ≤ b*W*z/k :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hz) hp.le
  linarith only [f.mean, hh, hx]

end LinearArboricity.TagTest
