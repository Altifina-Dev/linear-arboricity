import LinearArboricity.WaitingDivisions

/-! Score tests for all descendants of one sample. The initial score is
divided in the ratio of the costs, up to twice the step error. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling

variable {J : Type*} [Fintype J] {c : J → ℝ} {a s t u H k l x y : ℝ}

noncomputable def deviation (c : J → ℝ) (x : J → Bool) :=
  (∑ j, c j * TagTest.sign (x j)) / 2

lemma deviation_mean (c : J → ℝ) :
    mean (weight (fun _ : J => coin (1/2))) (deviation c) = 0 := by
  let f := fun _ : Unit => c
  have he : deviation c = fun x => TagTest.delta f x () * (2 : ℝ)⁻¹ := by
    funext x
    rw [deviation, div_eq_mul_inv]
    rfl
  rw [he, mean_mul, TagTest.delta_mean, zero_mul]

lemma deviation_change (c : J → ℝ) :
    Changes (deviation c) univ (fun j => |c j|) := by
  intro j _ x y he
  let f := fun _ : Unit => c
  change |TagTest.delta f x () / 2 - TagTest.delta f y () / 2| ≤ _
  rw [← sub_div, TagTest.delta_diff _ he, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold TagTest.sign
  split <;> split <;> norm_num

lemma deviation_read (c : J → ℝ) :
    Reads (deviation c) (univ.filter fun j => c j ≠ 0) := by
  intro x y he
  unfold deviation
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : c j = 0
  · simp [hj]
  · rw [he _ (mem_filter.mpr ⟨mem_univ _,hj⟩)]

lemma score_tail (ha : ∀ j, |c j| ≤ a) (ha' : 0 ≤ a)
    (hs : ∑ j, |c j| ≤ s) (ht : 0 ≤ t) (hh : H + t^2/8*(a*s) ≤ t*u) :
    mean (weight (fun _ : J => coin (1/2)))
      (fun x => if u < |deviation c x| then 1 else 0) ≤ 2*exp (-H) := by
  have he (j) : |c j|^2 ≤ a * |c j| :=
    (sq _).le.trans (mul_le_mul_of_nonneg_right (ha j) (abs_nonneg _))
  have hu := sum_le_sum (s := univ) (fun j _ => he j)
  rw [← mul_sum] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_left hs ha')
  have hh' := (add_le_add (le_refl H)
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ t^2/8))).trans hh
  refine hoeffding_tail (fun _ => coin_pos (by norm_num) (by norm_num))
    (fun _ => coin_sum _) (fun x y h => by rw [show x = y from funext (fun j => h j (mem_univ _))])
    (deviation_change c) ht hh' _ ?_
  intro x hx
  rw [deviation_mean, sub_zero]
  exact le_of_lt hx

inductive Halving (k x u : ℝ) : ℝ → ℝ → Prop where
  | start : Halving k x u k x
  | step {l y z : ℝ} (h : Halving k x u l y)
      (test : |z-y/2| ≤ u) : Halving k x u (l/2) z

lemma Halving.error (h : Halving k x u l y) (hk : 0 < k) (hu : 0 ≤ u) :
    |y - l/k*x| ≤ 2*u := by
  induction h with
  | start =>
    rw [div_self hk.ne', one_mul, sub_self, abs_zero]
    positivity
  | @step l y z h test ih =>
    rw [show l/2/k*x = (l/k*x)/2 by ring, abs_le]
    rw [abs_le] at test ih
    constructor <;> linarith only [test.1, test.2, ih.1, ih.2]

lemma Halving.two (h : Halving k x u 2 y) (hk : 0 < k) (hu : 0 ≤ u)
    {w η L : ℝ} (hx : 1/2*L*(η/20*k*w) ≤ x) :
    L*(η/20*w) - 2*u ≤ y := by
  have hh := (abs_le.mp (h.error hk hu)).1
  have he := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2/k)
  rw [show 2/k*(1/2*L*(η/20*k*w)) = L*(η/20*w) by field_simp] at he
  linarith only [he, hh]

end LinearArboricity.Terminal
