import LinearArboricity.WaitingTrialTerminal

/-! A score test can have both positive and negative summands.
Regrouping by the common sign gives the exact linear form whose
absolute value measures the error for each of the two children. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Scores
open Fragments TagTest LocalLemma Sampling

variable {E W : Type*} [Fintype W] {S : Finset E} {f : E → ℝ}
    {a H u t s : ℝ} {name : E → W} {bit : E → Bool}

noncomputable def form (S : Finset E) (f : E → ℝ) (name : E → W) (bit : E → Bool) (w : W) :=
  ∑ e ∈ S.filter (fun e => name e = w), f e * sign (bit e)

noncomputable def error (S : Finset E) (f : E → ℝ) (z : E → Bool) :=
  (∑ e ∈ S, f e * sign (z e)) / 2

omit [Fintype W] in
lemma error_child (S : Finset E) (f : E → ℝ) (z : E → Bool) (b : Bool) :
    |(∑ e ∈ S.filter fun e => z e = b, f e) - (∑ e ∈ S, f e)/2| = |error S f z| := by
  have he (e) : (if z e = b then f e else 0) - f e/2 = f e * sign (z e) * sign b/2 := by
    cases b <;> cases hz : z e <;> simp [sign] <;> ring
  have hh := sum_congr (s₁ := S) rfl (fun e _ => he e)
  simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul,← sum_filter] at hh
  rw [div_eq_mul_inv,hh,error,div_eq_mul_inv,abs_mul,abs_mul,abs_mul]
  have hb : |sign b| = 1 := by cases b <;> norm_num [sign]
  rw [hb,mul_one]

lemma regroup (S : Finset E) (f : E → ℝ) (name : E → W) (bit : E → Bool) (x : W → Bool) :
    error S f (fun e => x (name e) == bit e) = deviation (form S f name bit) x := by
  unfold error deviation form
  simp only [sum_mul,sum_filter]
  rw [sum_comm (s := univ)]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  have he : ∀ a b, sign (a == b) = sign b * sign a := by
    intro a b
    cases a <;> cases b <;> norm_num [sign]
  simp [ite_mul,he,mul_assoc]

omit [Fintype W] in
lemma form_bound (hf : ∀ e ∈ S, |f e| ≤ 1) (name : E → W) (bit : E → Bool) (w : W) :
    |form S f name bit w| ≤ ((S.filter fun e => name e = w).card:ℝ) := by
  have hh (e) : |sign (bit e)| = 1 := by cases hb : bit e <;> norm_num [sign,hb]
  unfold form
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,hh,mul_one]
  simpa using sum_le_sum (s := S.filter fun e => name e = w)
    (fun e he => hf e (mem_filter.mp he).1)

lemma form_total (hf : ∀ e ∈ S, |f e| ≤ 1) (name : E → W) (bit : E → Bool) :
    ∑ w, |form S f name bit w| ≤ (S.card:ℝ) := by
  refine (sum_le_sum (s := univ) fun w _ => form_bound hf name bit w).trans ?_
  simp only [card_filter,Nat.cast_sum]
  rw [sum_comm]
  simp

noncomputable def test (S : Finset E) (f : E → ℝ) (name : E → W) (bit : E → Bool)
    (H u : ℝ) (hf : ∀ e ∈ S, |f e| ≤ 1) (ha : 0 ≤ a)
    (hb : ∀ w, ((S.filter fun e => name e = w).card:ℝ) ≤ a)
    (ht : 0 ≤ t) (hh : H + t^2/8*(a*S.card) ≤ t*u) : TagTest.Test W where
  read := S.image name
  fail x := u < |error S f (fun e => x (name e) == bit e)|
  rate := H
  depends x y he := by
    have hu : error S f (fun e => x (name e) == bit e) =
        error S f (fun e => y (name e) == bit e) := by
      unfold error
      congr 1
      refine sum_congr rfl fun i hi => ?_
      dsimp only
      rw [he _ (mem_image_of_mem name hi)]
    rw [hu]
  tail := by
    simp only [regroup]
    exact score_tail (fun w => (form_bound hf name bit w).trans (hb w)) ha
      (form_total hf name bit) ht hh

end LinearArboricity.Terminal.Scores
