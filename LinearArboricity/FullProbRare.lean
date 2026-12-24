import LinearArboricity.FullProbProduct
import LinearArboricity.FullProbBernstein

/-! Lemma 3.3. A coordinate contributes to the second moment
about the zero outcome only when its bit is set. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

variable {J : Type*} [Fintype J] {a p t z : ℝ} {w : J → Bool → ℝ}
    {X : (J → Bool) → ℝ}

lemma rare_moment (hw : ∀ j v, 0 ≤ w j v) (hs : ∀ j, ∑ v, w j v = 1)
    (hp : ∀ j, w j true ≤ p) (hc : Changes X (fun _ => a)) (hz : |z| * a < 3) :
    mean (weight w) (fun y => exp (z*X y)) ≤ exp
      (z*mean (weight w) X + z^2*(Fintype.card J*p*a^2)/(2*(1-|z| * a/3))) := by
  let D := 2*(1-|z| * a/3)
  let b := z^2*(p*a^2)/D
  have he : z^2*(Fintype.card J*p*a^2)/(2*(1-|z| * a/3)) = ∑ _j : J, b := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    unfold b D
    ring
  rw [he]
  refine lift_moment hw hs hc fun j g hread hg => ?_
  let y₀ := fun _ : J => false
  have hn (y : J → Bool) : 0 ≤ weight w y := prod_nonneg fun j _ => hw j _
  refine bernstein_step hn (weight_sum hs) (g y₀) (fun y => hg y y₀) ?_ hz
  refine le_trans (b := mean (weight w) (fun y => (if y j = true then 1 else 0)*a^2)) ?_ ?_
  · refine mean_le hn fun y => ?_
    cases hy : y j with
    | false => simp [hread y y₀ hy]
    | true =>
      rw [if_pos rfl,one_mul,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg y y₀) _
  rw [mean_mul,mean_coordinate hs j (fun v => if v = true then 1 else 0)]
  simpa [mean] using mul_le_mul_of_nonneg_right (hp j) (sq_nonneg a)

lemma tilt {v : ℝ} (hv : 0 ≤ v) (ha : 0 < a) (ht : 0 < t) :
    ∃ z : ℝ, 0 ≤ z ∧ z*a < 3 ∧ z^2*v/(2*(1-z*a/3)) ≤ z*t - t^2/(2*(v+a*t/3)) := by
  rcases hv.eq_or_lt with he|hv
  · subst v
    refine ⟨2/a,by positivity,?_,?_⟩
    · field_simp
      norm_num
    · rw [mul_zero,zero_div,sub_nonneg]
      field_simp
      linarith only [mul_pos ht ha]
  let D := v+a*t/3
  have hd : 0 < D := by unfold D; positivity
  have hz : t/D*a < 3 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
    unfold D
    linarith
  refine ⟨t/D,by positivity,hz,?_⟩
  have he : 1-t/D*a/3 = v/D := by
    field_simp
    unfold D
    ring
  rw [he]
  change (t/D)^2*v/(2*(v/D)) ≤ t/D*t - t^2/(2*D)
  exact le_of_eq (by field_simp; ring)

/-- Coordinates can have different success probabilities.
A common upper bound is needed only for the true values. -/
theorem rare (hw : ∀ j v, 0 ≤ w j v) (hs : ∀ j, ∑ v, w j v = 1)
    (hp : ∀ j, w j true ≤ p) (hc : Changes X (fun _ => a)) (ha : 0 < a) (ht : 0 < t) :
    deviation (weight w) X t ≤
      2*exp (-(t^2)/(2*(Fintype.card J*p*a^2+a*t/3))) := by
  have hv : 0 ≤ Fintype.card J*p*a^2 := by
    rcases isEmpty_or_nonempty J with h|hj
    · simp
    · obtain ⟨j⟩ := hj
      have h := (hw j true).trans (hp j)
      positivity
  obtain ⟨u,hu,hu',h⟩ := tilt hv ha ht
  rw [neg_div]
  refine tails (fun _ => prod_nonneg fun _ _ => hw _ _) hu fun z hz => ?_
  have hz' : z^2 = u^2 := by rw [← hz,sq_abs]
  refine (rare_moment hw hs hp hc (z := z) (by rwa [hz])).trans ?_
  rw [hz,hz',exp_le_exp]
  linarith only [h]

end LinearArboricity.FullProb
