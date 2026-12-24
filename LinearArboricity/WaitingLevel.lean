import LinearArboricity.WaitingPair

/-! Pair tests at a whole level. Summing the multiplicity-sensitive bounds
gives a linear dependence on b in the exponent's denominator. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.TagTest
open Sampling LocalLemma

variable {V J I : Type*} [Fintype V] [Fintype J] [Fintype I]
    {m : I → V → J → ℕ} {c : I → V → J → ℝ} {k b K R : ℝ}

structure Level (m : I → V → J → ℕ) (c : I → V → J → ℝ) (k b K : ℝ) : Prop where
  data : ∀ i, Data (m i) (c i) k b
  cost : Fintype.card I * k = K
  bound : ∀ j, ∑ i, ∑ v, (m i v j : ℝ) ≤ b
  pos : 0 < K
  cap : 0 < b

noncomputable def pairs (c : I → V → J → ℝ) (k : ℝ) (u v : V) (x : J → Bool) :=
  ∑ i, pair (c i) k u v x

noncomputable def bias (c : I → V → J → ℝ) (k : ℝ) (u v : V) :=
  ∑ i, drift (c i) k u v

noncomputable def controls (m : I → V → J → ℕ) (u v : V) (j : J) :=
  ∑ i, ((m i u j : ℝ) + m i v j)

lemma Level.bias_sum (h : Level m c k b K) (u : V) :
    ∑ v, |bias c k u v| ≤ Fintype.card I * (b/2) := by
  refine (sum_le_sum (s := univ) (fun v _ => abs_sum_le_sum_abs
    (fun i => drift (c i) k u v) univ)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun i _ => (h.data i).drift_sum u)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ]

omit [Fintype V] in
lemma pairs_mean (c : I → V → J → ℝ) (k : ℝ) (u v : V) :
    mean (weight (fun _ : J => coin (1/2))) (pairs c k u v) = bias c k u v := by
  unfold pairs bias
  rw [Cut.mean_sum]
  exact sum_congr rfl fun i _ => pair_mean _ _ _ _

omit [Fintype V] [Fintype J] in
lemma controls_nn (m : I → V → J → ℕ) (u v : V) (j : J) : 0 ≤ controls m u v j :=
  sum_nonneg fun _ _ => by positivity

lemma Level.control (h : Level m c k b K) (u v : V) (j : J) :
    controls m u v j ≤ 2*b := by
  have he (v : V) : ∑ i, (m i v j : ℝ) ≤ b :=
    le_trans (sum_le_sum fun i _ => single_le_sum (f := fun x => (m i x j : ℝ))
      (fun x _ => Nat.cast_nonneg _) (mem_univ v)) (h.bound j)
  rw [controls, sum_add_distrib, two_mul]
  exact add_le_add (he _) (he _)

lemma Level.control_sum (h : Level m c k b K) (u v : V) :
    ∑ j, controls m u v j ≤ 4*K := by
  unfold controls
  rw [sum_comm]
  have he (i) : ∑ j, ((m i u j : ℝ) + m i v j) ≤ 4*k := by
    rw [sum_add_distrib]
    linarith only [(h.data i).rows u, (h.data i).rows v]
  refine (sum_le_sum (s := univ) (fun i _ => he i)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, ← h.cost]
  exact le_of_eq (by ring)

lemma Level.squares (h : Level m c k b K) (u v : V) :
    ∑ j, controls m u v j ^ 2 ≤ 8*b*K := by
  have he (j) : controls m u v j ^ 2 ≤ 2*b*controls m u v j :=
    (sq _).le.trans (mul_le_mul_of_nonneg_right (h.control u v j) (controls_nn _ _ _ _))
  refine (sum_le_sum (s := univ) (fun j _ => he j)).trans ?_
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (h.control_sum u v) h.cap.le]

lemma Level.change (h : Level m c k b K) (u v : V) :
    Changes (pairs c k u v) univ (controls m u v) := by
  intro j _ x y he
  unfold pairs controls
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (h.data i).pair_change u v he)

theorem Level.tail (h : Level m c k b K) (u v : V) (hr : 0 < R) :
    mean (weight (fun _ : J => coin (1/2)))
      (fun x => if K/R < |pairs c k u v x - bias c k u v| then 1 else 0) ≤
        2 * exp (-(K/(4*b*R^2))) := by
  have hp := h.pos
  have hb := h.cap
  let t := 1/(2*b*R)
  have he : K/(4*b*R^2) + t^2/8*(∑ j, controls m u v j^2) ≤ t*(K/R) := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (h.squares u v) (by positivity))) ?_
    unfold t
    exact le_of_eq (by field_simp; ring)
  refine hoeffding_tail (fun _ => coin_pos (by norm_num) (by norm_num))
    (fun _ => coin_sum _) (fun x y h => by rw [show x = y from funext (fun j => h j (mem_univ _))])
    (h.change u v) (show 0 ≤ t by unfold t; positivity) he _ ?_
  intro x hx
  rw [pairs_mean]
  exact le_of_lt hx

end LinearArboricity.TagTest
