import LinearArboricity.WaitingState

/-! Accounting for the tags and pool degrees at every waiting vertex. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Waiting
open Body Pool Scale Stage

universe u

variable {V : Type u} [Fintype V] {d r q : ℕ} {ks : List ℕ}
    {J U : SimpleGraph V} {Q : Fin ks.length → SimpleGraph V}
    {m : Fin ks.length → V → ℕ} {b : V → ℕ} {i : Fin ks.length}

lemma State.error (h : State J Q m b i.val U) (t : Tagged J d r ks m b) (v : V) :
    |(U.degree v : ℝ) - 2 * budget r ks i * share d J v| ≤
      8 * ((waiting i).card + (1 : ℝ)) := by
  let f (j : Fin ks.length) := (m j v : ℝ) - 2 * ks.get j * share d J v
  have hh : |∑ j ∈ waiting i, f j| ≤ ((waiting i).card : ℝ) * 8 := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have he := sum_le_sum (s := waiting i) fun j _ => (t.stages j).close v
    simpa [f, nsmul_eq_mul] using he
  have ht := abs_add_le ((b v : ℝ) - 2 * r * share d J v) (∑ j ∈ waiting i, f j)
  have hc : (U.degree v : ℝ) - 2 * budget r ks i * share d J v =
      (b v : ℝ) - 2 * r * share d J v + ∑ j ∈ waiting i, f j := by
    unfold f budget
    rw [h.count, pending_eq, sum_sub_distrib, ← sum_mul, ← mul_sum, ← Nat.cast_sum,
      ← Nat.cast_sum, waiting_cost]
    push_cast
    ring
  rw [hc]
  linarith only [ht, hh, t.rest.close v]

lemma pool_error (h : Pool.Large d) (r : ℕ) (Q : Fin ks.length → SimpleGraph V)
    (i : Fin ks.length) (p : ℝ) (v : V)
    (hh : ∀ j, time (tau d) r ks j * (p - 1 / L4 d) ≤ (Q j).degree v ∧
      ((Q j).degree v : ℝ) ≤ time (tau d) r ks j * (p + 1 / L4 d)) :
    |(∑ j ∈ waiting i, ((Q j).degree v : ℝ)) -
      (2 * budget r ks i - 2 * (1 - tau d) * ks.get i) * p| ≤
      2 * budget r ks i / L4 d := by
  have h1 := sum_le_sum (s := waiting i) fun j _ => (hh j).1
  have h2 := sum_le_sum (s := waiting i) fun j _ => (hh j).2
  rw [← sum_mul, waiting_time] at h1 h2
  have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.tau.2)
    (Nat.cast_nonneg (ks.get i))) (one_div_nonneg.mpr h.pos.le)
  rw [abs_le]
  simp only [div_eq_mul_inv] at h1 h2 he ⊢
  constructor <;> linarith only [h1, h2, he]

lemma tag_error (h : Pool.Large d) (hs : Schedule (Stage.minimum d) q ks r)
    (i : Fin ks.length) :
    8 * ((waiting i).card + (1 : ℝ)) ≤ budget r ks i / L4 d := by
  have hm : 8 * L4 d ≤ Stage.minimum d := by
    refine le_trans ?_ (minimum_bound d)
    have hh : 8 ≤ L4 d ^ 3 := (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) h.four 3)
    refine le_trans ?_ (pow_le_pow_right₀ h.one (show 4 ≤ 10 by decide))
    rw [pow_succ (L4 d) 3]
    exact mul_le_mul_of_nonneg_right hh h.pos.le
  have he : (((waiting i).card : ℝ) + 1) * Stage.minimum d ≤ budget r ks i := by
    exact_mod_cast error_budget hs i
  rw [le_div_iff₀ h.pos]
  linarith only [he, mul_le_mul_of_nonneg_left hm
    (show 0 ≤ ((waiting i).card : ℝ) + 1 by positivity)]

lemma slack_estimate (h : Pool.Large d) (q : ℕ) :
    q / L4 d + 2 * q / L4 d ≤ 2 * L4 d ^ (-(3:ℝ) / 4) * q := by
  have hh : 16 ≤ L4 d :=
    h.regular.scale.trans ((by simpa using pow_le_pow_right₀ h.regular.one (show 1 ≤ 5000 by decide) : L2 d ≤ L2 d ^ 5000).trans h.separate)
  have h2 : 2 ≤ L4 d ^ ((1 : ℝ) / 4) := by
    have hl := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hh
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    refine le_trans ?_ hl
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have he : L4 d ^ (-(3 : ℝ) / 4) * L4 d = L4 d ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add_one h.pos.ne']
    norm_num
  rw [← add_div, div_le_iff₀ h.pos]
  linarith only [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg q),
    congrArg (fun z : ℝ => z * q) he, Nat.cast_nonneg (α := ℝ) q]

end LinearArboricity.Waiting
