import LinearArboricity.ChoiceConcentrate

/-! A sharper upper tail for the number of selected edges meeting an
interval, using the exponential moment at log d. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Transfer
open LocalLemma Sampling

variable {E : Type*} [Fintype E] {p t H u : ℝ}

noncomputable def hits (S : Finset E) (x : E → Bool) : ℝ :=
  (S.filter fun i => x i).card

omit [Fintype E] in
lemma hits_read (S : Finset E) : Reads (hits S) S := by
  intro x y he
  unfold hits
  rw [filter_congr (fun i hi => by rw [he i hi] : ∀ i ∈ S, x i = true ↔ y i = true)]

lemma hits_moment (S : Finset E) (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℝ) :
    mean (weight (fun _ : E => coin p)) (fun x => exp (t * hits S x)) ≤
      exp (p * exp t * S.card) := by
  let f (i : E) (b : Bool) := coin p b * exp (if i ∈ S ∧ b = true then t else 0)
  have he (x : E → Bool) : weight (fun _ : E => coin p) x * exp (t * hits S x) =
      ∏ i, f i (x i) := by
    have hh : ∑ i, (if i ∈ S ∧ x i = true then t else 0) = t * hits S x := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have hset : univ.filter (fun i => i ∈ S ∧ x i = true) = S.filter (fun i => x i) :=
        by ext; simp
      rw [hset]
      rfl
    unfold f weight
    rw [← hh, Real.exp_sum, prod_mul_distrib]
  unfold mean
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  have hb (i : E) : ∑ b, f i b ≤ exp (if i ∈ S then p * exp t else 0) := by
    by_cases hi : i ∈ S
    · simp [f, hi, coin]
      linarith only [Real.add_one_le_exp (p * exp t), hp]
    · simp [f, hi, coin]
  refine le_trans (prod_le_prod (fun _ _ => sum_nonneg fun b _ =>
    mul_nonneg (coin_pos hp hp' b) (exp_pos _).le) (fun i _ => hb i)) ?_
  rw [← Real.exp_sum, ← sum_filter, sum_const, nsmul_eq_mul]
  have hs : univ.filter (fun i => i ∈ S) = S := by ext; simp
  rw [hs, mul_comm]

lemma hits_tail (S : Finset E) (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t)
    (hh : H ^ 2 + p * exp t * S.card ≤ t * u) :
    mean (weight (fun _ : E => coin p)) (fun x => if ¬ hits S x ≤ u then 1 else 0) ≤
      2 * exp (-(H ^ 2)) := by
  have he : exp (p * exp t * S.card - t * u) ≤ exp (-(H ^ 2)) :=
    exp_le_exp.mpr (by linarith)
  refine le_trans ?_ (he.trans (by linarith only [exp_pos (-(H ^ 2))]))
  rw [exp_sub, le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ (hits_moment S hp hp' t)
  unfold mean
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => coin_pos hp hp' _)
  dsimp only
  split
  · rename_i h
    rw [one_mul]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge h) ht)
  · rw [zero_mul]
    exact (exp_pos _).le

end LinearArboricity.Transfer
