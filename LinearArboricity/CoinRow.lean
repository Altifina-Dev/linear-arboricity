import LinearArboricity.ChoiceConcentrate
import LinearArboricity.Batch

/-! All tests in the two experiments, except the witness sums, are
centered sums of independent bits, with possibly unequal weights. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Splitting
open LocalLemma Sampling

universe u

variable {J : Type u} [Fintype J] {I : Type u} [Fintype I]
    {p a t c b v : ℝ} {w : J → ℝ} {S : Finset J}

noncomputable def centered (p : ℝ) (S : Finset J) (w : J → ℝ) (x : J → Bool) :=
  ∑ j ∈ S, w j * ((if x j then 1 else 0) - p)

omit [Fintype J] in
theorem reads (p : ℝ) (S : Finset J) (w : J → ℝ) :
    Reads (centered p S w) S := by
  intro x y he
  exact sum_congr rfl fun j hj => by rw [he j hj]

omit [Fintype J] in
theorem changes (p : ℝ) (hw : ∀ j ∈ S, 0 ≤ w j) :
    Changes (centered p S w) S w := by
  intro j hj x y hc
  unfold centered
  rw [← sum_sub_distrib,sum_eq_single_of_mem j hj]
  · have := hw j hj
    rw [← mul_sub,abs_mul,abs_of_nonneg this]
    cases x j <;> cases y j <;> simp [this,show -p - (1 - p) = -1 by ring]
  · exact fun i _ hi => by rw [hc i hi,sub_self]

theorem centered_mean (p : ℝ) (S : Finset J) (w : J → ℝ) :
    mean (weight (fun _ => coin p)) (centered p S w) = 0 := by
  let f (j : J) (x : J → Bool) := w j * ((if x j then 1 else 0) - p)
  let q := fun _ : J => coin p
  have he (j) : mean (weight q) (f j) = 0 := by
    unfold f
    rw [mul_mean,mean_sub,mean_const (weight_sum (p := q) (fun _ => coin_sum p)),
      mean_bit (q := fun _ => p) j,sub_self,mul_zero]
  unfold centered mean
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => he j

theorem failure (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : ∀ j ∈ S, 0 ≤ w j)
    (ht : 0 ≤ t) (ht' : ∀ j ∈ S, t * w j ≤ 1)
    (h : a + t^2 * (∑ j ∈ S, w j ^ 2) ≤ t * v) :
    mean (weight (fun _ => coin p))
      (fun x => if ¬ |centered p S w x| ≤ v then 1 else 0) ≤ 2 * exp (-a) := by
  refine difference_tail (p := fun _ => coin p) (a := fun _ => false) (q := fun _ => 1)
    (fun _ => coin_pos hp hp') (fun _ => coin_sum p)
    (fun _ => by simpa [mean,coin] using hp') (reads p S w) (changes p hw) ht ht'
    (h := a) (u := v) (by simpa using h) (fun x => ¬ |centered p S w x| ≤ v) ?_
  intro x hx
  rw [centered_mean,sub_zero]
  exact le_of_not_ge hx

end LinearArboricity.Splitting
