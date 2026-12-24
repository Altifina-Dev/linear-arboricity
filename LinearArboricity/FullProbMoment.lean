import LinearArboricity.CutTestMoment

/-! Exponential Markov bounds on a finite sample space.
Both signs of the tilt use the same moment budget. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

variable {Ω : Type*} [Fintype Ω] {w X : Ω → ℝ} {a t h : ℝ}

noncomputable def prob (w : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  mean w (fun x => if P x then 1 else 0)

noncomputable def deviation (w X : Ω → ℝ) (t : ℝ) :=
  prob w (fun x => t ≤ |X x - mean w X|)

lemma tails (hw : ∀ x, 0 ≤ w x) (ha : 0 ≤ a)
    (hm : ∀ z : ℝ, |z| = a →
      mean w (fun x => exp (z * X x)) ≤ exp (z * mean w X + a*t - h)) :
    deviation w X t ≤ 2*exp (-h) := by
  let F (z : ℝ) (x : Ω) := exp (z * X x) * exp (-z * mean w X - a*t)
  have he (z : ℝ) (hz : |z| = a) : mean w (F z) ≤ exp (-h) := by
    unfold F
    rw [mean_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (hm z hz) (exp_pos _).le) ?_
    rw [← exp_add]
    exact (congrArg exp (by ring)).le
  have hh (x : Ω) : (if t ≤ |X x - mean w X| then (1:ℝ) else 0) ≤ F a x + F (-a) x := by
    have hp (z) : 0 ≤ F z x := mul_nonneg (exp_pos _).le (exp_pos _).le
    split
    · rename_i hx
      rcases le_abs.mp hx with hy|hy
      · refine le_trans ?_ (le_add_of_nonneg_right (hp _))
        unfold F
        rw [← exp_add,one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left hy ha]
      · refine le_trans ?_ (le_add_of_nonneg_left (hp _))
        unfold F
        rw [← exp_add,one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left hy ha]
    · exact add_nonneg (hp _) (hp _)
  refine le_trans (mean_le hw hh) ?_
  rw [mean_add,two_mul]
  exact add_le_add (he _ (abs_of_nonneg ha)) (he _ (by rw [abs_neg,abs_of_nonneg ha]))

lemma gaussian (hw : ∀ x, 0 ≤ w x) (ht : 0 < t) (ha : 0 < a)
    (hm : ∀ z : ℝ, mean w (fun x => exp (z * X x)) ≤ exp (z * mean w X + z^2/8*a)) :
    deviation w X t ≤ 2*exp (-2*t^2/a) := by
  rw [show -2*t^2/a = -(2*t^2/a) by ring]
  refine tails hw (by positivity : 0 ≤ 4*t/a) fun z hz => (hm z).trans ?_
  rw [← sq_abs z,hz]
  exact (congrArg exp (by field_simp; ring)).le

end LinearArboricity.FullProb
