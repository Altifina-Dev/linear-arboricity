import LinearArboricity.Avoid
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A direct exponential-moment proof for reserving receiver edges in §4.
The weighted sum counts reserved endpoints, or bounds the number of lost edges. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Sampling

open LocalLemma

variable {J : Type*} [Fintype J] {p t θ n : ℝ}

noncomputable def coin (p : ℝ) : Bool → ℝ := fun b => if b then p else 1 - p

theorem coin_sum (p : ℝ) : ∑ b, coin p b = 1 := by simp [coin]

theorem coin_pos (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool) : 0 ≤ coin p b := by
  cases b <;> simp [coin, hp, hp']

noncomputable def draws (w : J → ℝ) (x : J → Bool) : ℝ := ∑ j, if x j then w j else 0

theorem moment_one (hp : 0 ≤ p) (ht : |t| ≤ 1 / 4) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 4) :
    (∑ b, coin p b * exp (t * (if b then a else 0))) ≤ exp ((p * t + 4 * p * t ^ 2) * a) := by
  have ht' : |t * a| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ha]
    linarith only [mul_le_mul ht ha' ha (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ht')
  have hk := mul_le_mul_of_nonneg_left he hp
  have hm := mul_le_mul_of_nonneg_left ha' (show 0 ≤ p * t ^ 2 * a by positivity)
  simp only [Fintype.sum_bool, coin, Bool.false_eq_true, if_false, if_true, mul_zero,
    exp_zero, mul_one]
  linarith only [hk, hm, Real.add_one_le_exp ((p * t + 4 * p * t ^ 2) * a)]

theorem moment (w : J → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 4)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : |t| ≤ 1 / 4) :
    mean (weight (fun _ : J => coin p)) (fun x => exp (t * draws w x)) ≤
      exp ((p * t + 4 * p * t ^ 2) * ∑ j, w j) := by
  let f (j : J) (b : Bool) := coin p b * exp (t * if b then w j else 0)
  have he (x : J → Bool) : weight (fun _ : J => coin p) x * exp (t * draws w x) =
      ∏ j, f j (x j) := by
    unfold f draws weight
    rw [mul_sum, Real.exp_sum, prod_mul_distrib]
  unfold mean
  simp_rw [he]
  rw [← Fintype.prod_sum f, mul_sum, Real.exp_sum]
  exact prod_le_prod (fun _ _ => sum_nonneg fun b _ =>
    mul_nonneg (coin_pos hp hp' b) (exp_pos _).le)
    (fun j _ => moment_one hp ht (hw j).1 (hw j).2)

theorem tail (w : J → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 4)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : |t| ≤ 1 / 4)
    (E : (J → Bool) → Prop) (a : ℝ) (he : ∀ x, E x → a ≤ t * draws w x) :
    mean (weight (fun _ : J => coin p)) (fun x => if E x then 1 else 0) ≤
      exp ((p * t + 4 * p * t ^ 2) * (∑ j, w j) - a) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ (moment w hw hp hp' ht)
  unfold mean
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => coin_pos hp hp' _)
  dsimp only
  split
  · rename_i h
    rw [one_mul]
    exact exp_le_exp.mpr (he x h)
  · rw [zero_mul]
    exact (exp_pos _).le

def fails (w : J → ℝ) (θ n : ℝ) (upper : Bool) (x : J → Bool) : Prop :=
  ¬ (if upper then draws w x ≤ θ / 20 * n else θ / 200 * n ≤ draws w x)

/-- A one-sided bound suffices for each event. This uses only the linear
sum of losses even when a listed edge meets two reserved edges. -/
theorem fail_bound (w : J → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 4)
    (hθ : 0 < θ) (hθ' : θ < 1 / 10) (hn : 0 ≤ n) (upper : Bool)
    (hu : ∑ j, w j ≤ 2 * n)
    (hl : upper = false → 9/10 * n ≤ ∑ j, w j) :
    mean (weight (fun _ : J => coin (θ / 50)))
        (fun x => if fails w θ n upper x then 1 else 0) ≤
      exp (-(θ ^ 2 * n) / 1000000) := by
  have hp : 0 ≤ θ / 50 := by positivity
  have hp' : θ / 50 ≤ 1 := by linarith
  have ht : |θ / 2000| ≤ 1 / 4 := by rw [abs_of_pos (by positivity)]; linarith
  have hq : 0 ≤ θ ^ 2 * n := by positivity
  have hm := mul_le_mul_of_nonneg_right hθ'.le hq
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ θ ^ 3 by positivity)
  cases upper
  · have ht' : |-(θ / 2000)| ≤ 1 / 4 := by rwa [abs_neg]
    refine le_trans (tail w hw hp hp' ht' (fails w θ n false)
      (-(θ / 2000) * (θ / 200 * n)) ?_) (exp_le_exp.mpr ?_)
    · intro x hx
      simp only [fails, Bool.false_eq_true, if_false, not_le] at hx
      exact mul_le_mul_of_nonpos_left hx.le (by linarith)
    · have hlow := mul_le_mul_of_nonneg_left (hl rfl) (sq_nonneg θ)
      linarith only [hu', hlow, hm, hq]
  · refine le_trans (tail w hw hp hp' ht (fails w θ n true)
      (θ / 2000 * (θ / 20 * n)) ?_) (exp_le_exp.mpr ?_)
    · intro x hx
      simp only [fails, if_true, not_le] at hx
      exact mul_le_mul_of_nonneg_left hx.le (by positivity)
    · have hhigh := mul_le_mul_of_nonneg_left hu (sq_nonneg θ)
      linarith only [hu', hhigh, hm, hq]

end LinearArboricity.Sampling
