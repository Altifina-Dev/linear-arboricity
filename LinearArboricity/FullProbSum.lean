import LinearArboricity.FullProbChernoff

/-! The independent summands need only take values in [0,1].
They may have infinite ranges. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

namespace Inputs

variable {Ω J : Type*} (P : Inputs Ω J) {A : Finset J} {X : Ω → ℝ} {t s : ℝ}

lemma unit_moment (h : P.rv A X) (hx : ∀ x, 0 ≤ X x ∧ X x ≤ 1) :
    P.PoissonBound A X := by
  intro z
  have he : P.rv A (fun x => exp (z*X x)) := by
    refine P.exponential (P.scale z h) ⟨|z|,fun x => ?_⟩
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul,abs_of_nonneg (hx x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx x).2
  refine ⟨he,le_trans (P.mono he (P.add (P.const A 1) (P.scale (exp z-1) h))
    (fun x => chord (hx x).1 (hx x).2 z)) ?_⟩
  rw [P.linear (P.const A 1) (P.scale _ h),P.scalar _ h,P.norm,add_comm]
  exact Real.add_one_le_exp _

variable [Fintype J] {Z : J → Ω → ℝ}

lemma sum_moment (h : ∀ j, P.rv {j} (Z j)) (hx : ∀ j x, 0 ≤ Z j x ∧ Z j x ≤ 1) :
    P.PoissonBound univ (fun x => ∑ j, Z j x) := by
  intro z
  let F (j : J) (x : Ω) := exp (z*Z j x)
  have he (j) : P.rv {j} (F j) := (P.unit_moment (h j) (hx j) z).1
  obtain ⟨hf,hh⟩ := P.product (s := univ) he
  have hs := P.add_up (s := univ) (X := Z) (A := univ)
    (fun j _ => P.widen (subset_univ _) (h j))
  rw [hs.2,mul_sum,Real.exp_sum]
  have he' : (fun x => exp (z*∑ j, Z j x)) = fun x => ∏ j, F j x := by
    ext x
    rw [mul_sum,Real.exp_sum]
  rw [he',hh]
  exact ⟨hf,prod_le_prod (fun j _ => P.nonneg (he _) (fun _ => (exp_pos _).le))
    (fun j _ => (P.unit_moment (h j) (hx j) z).2)⟩

/-- Lemma 3.4 for a sum of independent [0,1]-valued random variables. -/
theorem chernoff (h : ∀ j, P.rv {j} (Z j)) (hx : ∀ j x, 0 ≤ Z j x ∧ Z j x ≤ 1)
    (ht : 0 < t) (hs : P.E (fun x => ∑ j, Z j x) < s) :
    let X := fun x => ∑ j, Z j x
    let m := P.E X
    P.prob (fun x => t ≤ |X x-m|) ≤ 2*exp (-(t^2)/(2*m+t)) ∧
    P.prob (fun x => s ≤ X x) ≤ (exp 1*m/s)^s := by
  have hr := (P.add_up (s := univ) (X := Z) (A := univ)
    (fun j _ => P.widen (subset_univ _) (h j))).1
  have hn (x) : 0 ≤ ∑ j, Z j x := sum_nonneg fun j _ => (hx j x).1
  exact ⟨P.close_tail hr hn (P.sum_moment h hx) ht,P.far_tail hr hn (P.sum_moment h hx) hs⟩

end Inputs
end LinearArboricity.FullProb
