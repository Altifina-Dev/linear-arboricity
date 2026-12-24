import LinearArboricity.FullProbMoment

/-! A rational majorant for the exponential, with the coefficient
one third in the denominator of Bernstein's inequality. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

lemma rational_exp (x : ℝ) : (6-2*x)*exp x ≤ 6+4*x+x^2 := by
  let f (z : ℝ) := (6+4*z+z^2)*exp (-z) - (6-2*z)
  let g (z : ℝ) := 2 - (2+2*z+z^2)*exp (-z)
  have he (z : ℝ) : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-z)) z := by
    simpa using (hasDerivAt_id' z).neg.exp
  have hf (z : ℝ) : HasDerivAt f (g z) z := by
    have hu := (hasDerivAt_id' z).pow 2
    have hv := (((hasDerivAt_const z (6:ℝ)).add
      ((hasDerivAt_id' z).const_mul 4)).add hu).mul (he z)
    convert hv.sub ((hasDerivAt_const z (6:ℝ)).sub ((hasDerivAt_id' z).const_mul 2)) using 1
    unfold g
    norm_num
    ring
  have hg (z : ℝ) : HasDerivAt g (z^2 * exp (-z)) z := by
    have hu := (hasDerivAt_id' z).pow 2
    have hv := (((hasDerivAt_const z (2:ℝ)).add
      ((hasDerivAt_id' z).const_mul 2)).add hu).mul (he z)
    convert (hasDerivAt_const z (2:ℝ)).sub hv using 1
    norm_num
    ring
  have hm : Monotone g := by
    refine monotone_of_deriv_nonneg (fun z => (hg z).differentiableAt) fun z => ?_
    rw [(hg z).deriv]
    positivity
  have hd : Differentiable ℝ f := fun z => (hf z).differentiableAt
  have hg₀ : g 0 = 0 := by norm_num [g]
  have hf₀ : f 0 = 0 := by norm_num [f]
  have hh : f 0 ≤ f x := by
    rcases le_total 0 x with hx|hx
    · have h : MonotoneOn f (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn
          hd.differentiableOn fun z hz => ?_
        rw [(hf z).deriv,← hg₀]
        exact hm (interior_subset hz)
      exact h (Set.left_mem_Ici) hx hx
    · have h : AntitoneOn f (Set.Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic _) hd.continuous.continuousOn
          hd.differentiableOn fun z hz => ?_
        rw [(hf z).deriv,← hg₀]
        exact hm (Set.mem_Iic.mp (interior_subset hz))
      exact h hx (Set.right_mem_Iic) hx
  rw [hf₀] at hh
  rw [← le_div_iff₀ (exp_pos x),div_eq_mul_inv,← Real.exp_neg]
  exact sub_nonneg.mp hh

lemma bernstein_exp {x u : ℝ} (hx : x ≤ u) (hu : u < 3) :
    exp x ≤ 1+x + x^2/(2*(1-u/3)) := by
  have ht : 0 < 2*(1-x/3) := by linarith
  refine le_trans (b := 1+x + x^2/(2*(1-x/3))) ?_
    (add_le_add_left (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith)
      (by linarith)) _)
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  linarith only [rational_exp x]

variable {Ω : Type*} [Fintype Ω] {w g : Ω → ℝ} {a v z : ℝ}

lemma bernstein_step (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) (b : ℝ)
    (hg : ∀ x, |g x-b| ≤ a) (hv : mean w (fun x => (g x-b)^2) ≤ v) (hz : |z| * a < 3) :
    mean w (fun x => exp (z*g x)) ≤ exp (z * mean w g + z^2*v/(2*(1-|z| * a/3))) := by
  let d := 2*(1-|z| * a/3)
  have hd : 0 < d := by unfold d; linarith
  have he (x : Ω) : exp (z*g x) ≤
      (1 + z*(g x-b) + (z^2/d)*(g x-b)^2)*exp (z*b) := by
    rw [← div_le_iff₀ (exp_pos _),← exp_sub,← mul_sub]
    have hu : z*(g x-b) ≤ |z| * a := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _))
    refine (bernstein_exp hu hz).trans_eq ?_
    unfold d
    ring
  refine le_trans (mean_le hw he) ?_
  rw [mean_mul,mean_add,mean_add,mean_const hs,mul_mean,mean_sub,mean_const hs,
    mul_mean,← le_div_iff₀ (exp_pos _),← exp_sub]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [show z^2*v/(2*(1-|z| * a/3)) = z^2/d*v by unfold d; ring]
  linarith only [mul_le_mul_of_nonneg_left hv (div_nonneg (sq_nonneg z) hd.le)]

end LinearArboricity.FullProb
