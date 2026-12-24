import LinearArboricity.FullProbMoment

/-! Elementary estimates for the exponential and its inverse. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

lemma chord {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (z : ℝ) :
    exp (z*x) ≤ 1+(exp z-1)*x := by
  have hh (t : ℝ) : (t-z*x+1)*exp (z*x) ≤ exp t := by
    rw [← le_div_iff₀ (exp_pos _),← exp_sub]
    exact Real.add_one_le_exp _
  have h₀ := hh 0
  rw [exp_zero] at h₀
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (hh z) hx]

lemma exp_sides {z : ℝ} (hz : 0 ≤ z) : exp (-z) + z ≤ exp z - z := by
  let f (x : ℝ) := exp x - exp (-x) - 2*x
  have hd (x) : HasDerivAt f (exp x + exp (-x) - 2) x := by
    have hh := ((hasDerivAt_exp x).sub (hasDerivAt_id' x).neg.exp).sub
      ((hasDerivAt_id' x).const_mul 2)
    simpa [f,sub_neg_eq_add] using hh
  have hm : Monotone f := by
    refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).deriv]
    linarith only [Real.add_one_le_exp x,Real.add_one_le_exp (-x)]
  have he := hm hz
  change f 0 ≤ f z at he
  unfold f at he
  rw [neg_zero] at he
  linarith only [he]

lemma log_aux {z : ℝ} (hz : 0 ≤ z) : 2*(exp z-1) ≤ z*(exp z+1) := by
  let f (x : ℝ) := x*(exp x+1) - 2*(exp x-1)
  have hd (x) : HasDerivAt f ((x-1)*exp x+1) x := by
    have hh := ((hasDerivAt_id' x).mul ((hasDerivAt_exp x).add_const 1)).sub
      (((hasDerivAt_exp x).sub_const 1).const_mul 2)
    convert hh using 1
    ring
  have hm : Monotone f := by
    refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).deriv]
    have hn := Real.add_one_le_exp (-x)
    rw [Real.exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hn
    linarith only [hn]
  have he := hm hz
  change f 0 ≤ f z at he
  unfold f at he
  rw [exp_zero] at he
  linarith only [he]

lemma log_deviation {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    let z := log ((m+t)/m)
    0 < z ∧ ∀ u : ℝ, |u| = z → (exp u-1)*m - u*m - z*t ≤ -(t^2)/(2*m+t) := by
  let z := log ((m+t)/m)
  have hz : 0 < z := Real.log_pos ((one_lt_div hm).mpr (by linarith))
  have he : exp z = (m+t)/m := Real.exp_log (by positivity)
  have hy : 2*t ≤ z*(2*m+t) := by
    have h := log_aux hz.le
    rw [he] at h
    field_simp at h
    linarith only [h]
  refine ⟨hz,fun u hu => ?_⟩
  have hh : exp u-u ≤ exp z-z := by
    rcases (abs_eq hz.le).mp hu with rfl|rfl
    · exact le_rfl
    · rw [sub_neg_eq_add]
      exact exp_sides hz.le
  have hx : (exp u-1)*m-u*m-z*t ≤ t-z*(m+t) := by
    have h₁ : exp z*m = m+t := by rw [he,div_mul_cancel₀ _ hm.ne']
    linarith only [h₁,mul_le_mul_of_nonneg_right hh hm.le]
  refine hx.trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hy (add_pos hm ht).le]

end LinearArboricity.FullProb
