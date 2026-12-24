import LinearArboricity.ChoiceMoment

/-! Two-sided tails for bounded differences and rare trials. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Sampling

open LocalLemma

variable {J A : Type*} [Fintype J] [Fintype A] {p : J → A → ℝ}
    {f : (J → A) → ℝ} {a : J → A} {q c : J → ℝ} {t h u : ℝ} {s : Finset J}

theorem difference_tail (hw : ∀ j b, 0 ≤ p j b) (hs : ∀ j, ∑ b, p j b = 1)
    (hq : ∀ j, mean (p j) (fun b ↦ if b = a j then 0 else 1) ≤ q j)
    (hr : Reads f s) (hc : Changes f s c) (ht : 0 ≤ t) (ht' : ∀ j ∈ s, t * c j ≤ 1)
    (hh : h + t^2 * (∑ j ∈ s, q j * c j ^ 2) ≤ t * u)
    (bad : (J → A) → Prop) [DecidablePred bad]
    (he : ∀ x, bad x → u ≤ |f x - mean (weight p) f|) :
    mean (weight p) (fun x ↦ if bad x then 1 else 0) ≤ 2 * exp (-h) := by
  let m := mean (weight p) f
  let F (z : ℝ) (x : J → A) := exp (z * f x) * exp (-z * m - t * u)
  have hb (z : ℝ) (hz : |z| = t) : mean (weight p) (F z) ≤ exp (-h) := by
    have hc' (j) (hj : j ∈ s) : |z| * c j ≤ 1 := by rw [hz]; exact ht' j hj
    unfold F
    rw [mean_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (difference_moment hw hs hq hr hc hc') (exp_pos _).le) ?_
    have hz' : z^2 = t^2 := by rw [← hz, sq_abs]
    rw [← exp_add, hz', exp_le_exp]
    unfold m
    linarith only [hh]
  have hl (x) : (if bad x then 1 else 0 : ℝ) ≤ F t x + F (-t) x := by
    have hpos (z) : 0 ≤ F z x := mul_nonneg (exp_pos _).le (exp_pos _).le
    split
    · rename_i hx
      rcases le_abs.mp (he x hx) with h₁ | h₂
      · refine le_trans ?_ (le_add_of_nonneg_right (hpos _))
        unfold F m
        rw [← exp_add, Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left h₁ ht]
      · refine le_trans ?_ (le_add_of_nonneg_left (hpos _))
        unfold F m
        rw [← exp_add, Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left h₂ ht]
    · exact add_nonneg (hpos _) (hpos _)
  refine le_trans (mean_le (fun _ ↦ prod_nonneg fun _ _ ↦ hw _ _) hl) ?_
  rw [mean_add, two_mul]
  exact add_le_add (hb _ (abs_of_nonneg ht)) (hb _ (by rw [abs_neg, abs_of_nonneg ht]))

theorem coin_baseline (p : ℝ) :
    mean (coin p) (fun b ↦ if b = false then 0 else 1) = p := by
  simp [mean, coin]

theorem trivial_baseline {A : Type*} [Fintype A] (p : A → ℝ) (a : A)
    (hp : ∀ b, 0 ≤ p b) (hs : ∑ b, p b = 1) :
    mean p (fun b ↦ if b = a then 0 else 1) ≤ 1 :=
  le_trans (mean_le hp (g := fun _ ↦ 1) fun _ ↦ by split <;> norm_num) (mean_const hs _).le

end LinearArboricity.Sampling
