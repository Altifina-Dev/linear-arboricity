import LinearArboricity.FullProbExchange

/-! Lemma 3.2. Exposure of a bijection one image at a time gives
one conditional Hoeffding estimate for each domain element. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

variable {S T : Type*} [Fintype S] [Fintype T] {a z t : ℝ} {X : (S ≃ T) → ℝ}
    {U : Finset S} {i : S} {b x y : S ≃ T}

lemma reveal (hi : i ∉ U) (b : S ≃ T) (X : (S ≃ T) → ℝ) :
    average (fiber (insert i U) b) (fun x => average (fiber U x) X) =
    average (fiber (insert i U) b) X := by
  refine Eq.trans ?_ (avg_partition _ (fun x : S ≃ T => x i) X)
  exact avg_eq fun x hx => by rw [restrict_fiber hi hx]

lemma bijection_moment (hc : ∀ (f : S ≃ T) (j k : S), |X f - X ((Equiv.swap j k).trans f)| ≤ a)
    (U : Finset S) (b : S ≃ T) (z : ℝ) :
    average (fiber U b) (fun x => exp (z*X x)) ≤
      exp (z*average (fiber U b) X + z^2/8*(U.card*a^2)) := by
  induction U using Finset.induction_on generalizing b with
  | empty =>
    have he : fiber ∅ b = {b} := by
      ext f
      simp only [in_fiber,mem_singleton,notMem_empty,not_false_eq_true,forall_true_left]
      exact ⟨Equiv.ext,fun h => h ▸ fun _ => rfl⟩
    simp [he,avg_sum]
  | @insert i U hi ih =>
    let P := fiber (insert i U) b
    let g (x) := z*average (fiber U x) X
    have hh := avg_hoeffding (s := P) (f := g) ⟨b,self_fiber _ _⟩ (a := |z| * a)
      (fun x hx y hy => by
        unfold g
        rw [← mul_sub,abs_mul]
        exact mul_le_mul_of_nonneg_left (avg_exchange hc hx hy) (abs_nonneg _))
    have hg : average P g = z * average P X := by
      unfold g average
      rw [mul_mean]
      exact congrArg (z * ·) (reveal hi b X)
    rw [hg,mul_pow,sq_abs] at hh
    rw [← reveal hi b (fun x => exp (z*X x))]
    refine le_trans (avg_le (fun x _ => ih x)) ?_
    let v := z^2/8*(U.card*a^2)
    change mean (onSet P) (fun x => exp (g x + v)) ≤ _
    simp_rw [Real.exp_add (g _)]
    rw [mean_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hh (exp_pos _).le) ?_
    rw [← exp_add,card_insert_of_notMem hi,Nat.cast_succ]
    unfold v P
    exact (congrArg exp (by ring)).le

/-- The probability and mean are uniform on the type of all bijections. -/
theorem bijection (he : Fintype.card S = Fintype.card T) (hn : 1 ≤ Fintype.card S)
    (hc : ∀ (f : S ≃ T) (j k : S), |X f - X ((Equiv.swap j k).trans f)| ≤ a)
    (ha : 0 < a) (ht : 0 < t) :
    deviation (onSet univ) X t ≤ 2*exp (-2*t^2/(Fintype.card S*a^2)) := by
  have hp : (0:ℝ) < Fintype.card S := by exact_mod_cast hn
  refine gaussian (onSet_nonneg _) ht (by positivity) fun z => ?_
  let b := Fintype.equivOfCardEq he
  have hh : fiber univ b = univ := by ext; simp [in_fiber]
  simpa only [hh,card_univ] using bijection_moment hc univ b z

end LinearArboricity.FullProb
