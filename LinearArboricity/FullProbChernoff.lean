import LinearArboricity.FullProbExpectation
import LinearArboricity.FullProbLog

/-! A common moment estimate gives both conclusions of Lemma 3.4.
Zero mean is handled separately, including the upper tail. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

namespace Inputs

variable {Ω J : Type*} (P : Inputs Ω J) {A : Finset J} {X : Ω → ℝ} {t s : ℝ}

def PoissonBound (A : Finset J) (X : Ω → ℝ) :=
  ∀ z : ℝ, P.rv A (fun x => exp (z*X x)) ∧
    P.E (fun x => exp (z*X x)) ≤ exp ((exp z-1)*P.E X)

lemma no_mass (h : P.rv A X) (hz : P.E X = 0) (hn : ∀ x, 0 ≤ X x) (ht : 0 < t) :
    P.prob (fun x => t ≤ X x) ≤ 0 := by
  refine le_trans (P.mono (P.event t h) (P.scale t⁻¹ h) ?_) ?_
  · intro x
    dsimp only
    rw [inv_mul_eq_div]
    split
    · exact (one_le_div ht).mpr (by assumption)
    · exact div_nonneg (hn _) ht.le
  rw [P.scalar _ h,hz,mul_zero]

lemma far_tail (h : P.rv A X) (hn : ∀ x, 0 ≤ X x) (hm : P.PoissonBound A X) (hs : P.E X < s) :
    P.prob (fun x => s ≤ X x) ≤ (exp 1*P.E X/s)^s := by
  have hp := P.nonneg h hn
  have hs₀ := hp.trans_lt hs
  rcases hp.eq_or_lt with hz|hp
  · exact (P.no_mass h hz.symm hn hs₀).trans (Real.rpow_nonneg (by positivity) _)
  let z := log (s/P.E X)
  have hz : 0 < z := Real.log_pos ((one_lt_div hp).mpr hs)
  have hu : exp z = s/P.E X := Real.exp_log (by positivity)
  have he : exp 1*P.E X/s = exp (1-z) := by
    rw [exp_sub,hu]
    field_simp
  rw [he,← Real.exp_mul]
  have hr := P.mono (P.event s h) (P.scale (exp (-(z*s))) (hm z).1)
  apply le_trans (hr ?_)
  · rw [P.scalar _ (hm z).1]
    refine le_trans (mul_le_mul_of_nonneg_left (hm z).2 (exp_pos _).le) ?_
    rw [← exp_add,exp_le_exp]
    have h₁ : exp z * P.E X = s := by rw [hu,div_mul_cancel₀ _ hp.ne']
    linarith only [h₁,hp]
  · intro x
    rw [← exp_add]
    split
    · rename_i hx
      rw [one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hx hz.le]
    · exact (exp_pos _).le

lemma close_tail (h : P.rv A X) (hn : ∀ x, 0 ≤ X x) (hm : P.PoissonBound A X)
    (ht : 0 < t) :
    P.prob (fun x => t ≤ |X x-P.E X|) ≤ 2*exp (-(t^2)/(2*P.E X+t)) := by
  have hp := P.nonneg h hn
  rcases hp.eq_or_lt with hz|hp
  · simp only [← hz,sub_zero,abs_of_nonneg (hn _)]
    exact (P.no_mass h hz.symm hn ht).trans (by positivity)
  let z := log ((P.E X+t)/P.E X)
  obtain ⟨hz,he⟩ := log_deviation hp ht
  let F (u : ℝ) (x : Ω) := exp (-u*P.E X-z*t)*exp (u*X x)
  have hf (u) : P.rv A (F u) := P.scale _ (hm u).1
  have hh (u) (hu : |u| = z) : P.E (F u) ≤ exp (-(t^2)/(2*P.E X+t)) := by
    unfold F
    rw [P.scalar _ (hm u).1]
    refine le_trans (mul_le_mul_of_nonneg_left (hm u).2 (exp_pos _).le) ?_
    rw [← exp_add,exp_le_exp]
    have he' := he u hu
    change (exp u-1)*P.E X - u*P.E X - z*t ≤ _ at he'
    linarith only [he']
  refine le_trans (P.mono (P.event t (P.absolute (P.sub h (P.const A _))))
    (P.add (hf z) (hf (-z))) ?_) ?_
  · intro x
    dsimp only
    have hu (u) : 0 ≤ F u x := mul_nonneg (exp_pos _).le (exp_pos _).le
    split
    · rename_i hx
      rcases le_abs.mp hx with hy|hy
      · refine le_trans ?_ (le_add_of_nonneg_right (hu _))
        unfold F
        rw [← exp_add,one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left hy hz.le]
      · refine le_trans ?_ (le_add_of_nonneg_left (hu _))
        unfold F
        rw [← exp_add,one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left hy hz.le]
    · exact add_nonneg (hu _) (hu _)
  rw [P.linear (hf z) (hf (-z)),two_mul]
  exact add_le_add (hh _ (abs_of_pos hz)) (hh _ (by rw [abs_neg,abs_of_pos hz]))

end Inputs
end LinearArboricity.FullProb
