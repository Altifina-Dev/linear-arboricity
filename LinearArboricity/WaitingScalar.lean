import LinearArboricity.WaitingVector

/-! The scalar estimates along any branch of a stage. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.TagTest
open Body Scale Waiting Stage

variable {V : Type*} [Fintype V] {J : SimpleGraph V} {d k n : ℕ} {a s A R : ℝ}
    {g P U : V → ℝ} {Y : Finset V} {b : V → ℕ}

inductive Along (g : V → ℝ) (s A R : ℝ) (U : V → ℝ) : ℕ → (V → ℝ) → Prop where
  | start : Along g s A R U 0 U
  | step {n : ℕ} {F H : V → ℝ} (h : Along g s A R U n F)
      (test : |∑ v, g v * (H v - F v)| ≤ A/R*s) : Along g s A R U (n+1) H

lemma Along.error (h : Along g s A R U n P) (p : V → ℝ) :
    |∑ v, g v * (P v - p v)| ≤ |∑ v, g v * (U v - p v)| + n * (A/R*s) := by
  induction h with
  | start => simp
  | @step n F H h test ih =>
    have he : (∑ v, g v * (H v - p v)) =
        (∑ v, g v * (H v - F v)) + ∑ v, g v * (F v - p v) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
    rw [he, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans (by linarith only [test, ih])

lemma initial_error (t : Balanced J d k b) (h : Vector Y g s A)
    (hk : 0 < (k : ℝ)) (ha : 0 < A) :
    |∑ v, g v * ((b v : ℝ) / (2*k) - share d J v)| ≤ 8*A/k*s := by
  have he (v) : |(b v : ℝ) / (2*k) - share d J v| ≤ 4 / k := by
    rw [abs_le]
    have hh := abs_le.mp (t.close v)
    constructor <;> field_simp <;> linarith only [hh.1, hh.2]
  have hs : (∑ v, g v * ((b v : ℝ) / (2*k) - share d J v)) =
      ∑ v ∈ Y, g v * ((b v : ℝ) / (2*k) - share d J v) := by
    symm
    exact sum_subset (subset_univ Y) fun v _ hv => by rw [h.zero v hv, zero_mul]
  rw [hs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu (v) (hv : v ∈ Y) : |g v * ((b v : ℝ) / (2*k) - share d J v)| ≤ A * (4/k) := by
    rw [abs_mul]
    exact mul_le_mul (h.range v hv) (he v) (abs_nonneg _) ha.le
  refine (sum_le_sum hu).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h.size (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma scale_budget (hd : Pool.Large d) (hk : Stage.minimum d ≤ k)
    (hn : (n : ℝ) ≤ L2 d ^ 2) :
    8 * L2 d ^ 12 / k + n * (L2 d ^ 12 / L4 d) ≤ L4 d ^ (-(3 : ℝ)/4) := by
  have hp := hd.pos
  have ha := hd.regular.pos
  have hl : L4 d ≤ (k : ℝ) := by
    refine le_trans ?_ ((minimum_bound d).trans (Nat.cast_le.mpr hk))
    simpa using pow_le_pow_right₀ hd.one (show 1 ≤ 10 by decide)
  have he : 8 + (n : ℝ) ≤ L2 d ^ 3 := by
    nlinarith only [hd.regular.scale, hn, mul_le_mul_of_nonneg_right hd.regular.scale
      (sq_nonneg (L2 d))]
  have hh : L2 d ^ 60 ≤ L4 d :=
    (pow_le_pow_right₀ hd.regular.one (by decide : 60 ≤ 5000)).trans hd.separate
  have hu : L2 d ^ 15 ≤ L4 d ^ ((1 : ℝ)/4) := by
    have hh' := Real.rpow_le_rpow (by positivity) hh (show 0 ≤ (1 : ℝ)/4 by norm_num)
    rw [← Real.rpow_natCast_mul ha.le, show ((60 : ℕ) : ℝ)*(1/4) = (15 : ℕ) by norm_num,
      Real.rpow_natCast] at hh'
    exact hh'
  refine le_trans (add_le_add (div_le_div_of_nonneg_left (by positivity) hp hl) le_rfl) ?_
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ hp, ← Real.rpow_add_one hp.ne',
    show -(3 : ℝ) / 4 + 1 = 1 / 4 by norm_num]
  linarith only [hu, mul_le_mul_of_nonneg_right he (pow_nonneg ha.le 12)]

theorem scalar (hd : Pool.Large d) (t : Balanced J d k b) (hk : Stage.minimum d ≤ k)
    (hn : (n : ℝ) ≤ L2 d ^ 2) (h : Vector Y g s (L2 d ^ 12))
    (p : Along g s (L2 d ^ 12) (L4 d) (fun v => (b v : ℝ)/(2*k)) n P) :
    |∑ v, g v * (P v - share d J v)| ≤ L4 d ^ (-(3 : ℝ)/4) * s := by
  have hs : 0 ≤ s := by linarith only [h.size, Nat.cast_nonneg (α := ℝ) Y.card]
  have hp : (0 : ℝ) < k := by exact_mod_cast ((minimum_power d).pos.trans_le hk)
  refine (p.error (share d J)).trans ?_
  have hi := initial_error t h hp (pow_pos hd.regular.pos _)
  linarith only [hi, mul_le_mul_of_nonneg_right (scale_budget hd hk hn) hs]

end LinearArboricity.TagTest
