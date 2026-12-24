import LinearArboricity.WaitingLevel
import LinearArboricity.WaitingScalar

/-! Pair counts through successive levels and their exceptional vertices. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.TagTest
open Body Scale Waiting Stage

variable {V J I : Type*} [Fintype V] [Fintype J] [Fintype I]
    {F : SimpleGraph V} {d k : ℕ} {a : V → ℕ} {b K R : ℝ}

noncomputable def score (k x y : ℝ) := x*y/(4*k)

lemma score_step (k x y p q : ℝ) :
    score (k/2) x y + score (k/2) p q =
      score k (x+p) (y+q) + (x-p)*(y-q)/(4*k) := by
  unfold score
  by_cases hk : k = 0
  · simp [hk]
  field_simp
  ring

omit [Fintype V] in
lemma pair_step (k : ℝ) (x : J → Bool) (u v : V)
    (c : I → V → J → ℝ) (l r : I → V → ℝ)
    (h : ∀ i w, l i w - r i w = delta (c i) x w) :
    ∑ i, (score (k/2) (l i u) (l i v) + score (k/2) (r i u) (r i v)) =
      (∑ i, score k (l i u + r i u) (l i v + r i v)) + pairs c k u v x := by
  unfold pairs pair
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [score_step, h, h]

lemma score_first (h : Balanced F d k a) (hk : 0 < (k : ℝ))
    (ha : ∀ v, a v ≤ 2*k) (hp : ∀ v, |share d F v| ≤ 1) (u v : V) :
    |score k (a u) (a v) - k * share d F u * share d F v| ≤ 8 := by
  let z w := (a w : ℝ)/(2*k)
  have he (w) : |z w| ≤ 1 := by
    unfold z
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast ha w
  have hh : score k (a u) (a v) - k * share d F u * share d F v =
      (a u - 2 * k * share d F u) * z v / 2 +
      share d F u * (a v - 2*k*share d F v) / 2 := by
    unfold z score
    field_simp
    ring
  rw [hh]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [mul_le_mul (h.close u) (he v) (abs_nonneg _) (by norm_num),
    mul_le_mul (hp u) (h.close v) (abs_nonneg _) (by norm_num)]

noncomputable def error (D : I → V → V → ℝ) (u v : V) :=
  ∑ i, |D i u v|

variable {D T : I → V → V → ℝ} {n : I → ℝ}

lemma drift_total (h : ∀ i u, ∑ v, |D i u v| ≤ n i * (b/2))
    (hb : 0 < b) (hn : ∑ i, n i ≤ K) (u : V) :
    ∑ v, error D u v ≤ K * (b/2) := by
  unfold error
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun i _ => h i u)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

lemma few_large (h : ∀ i u, ∑ v, |D i u v| ≤ n i * (b/2))
    (hb : 0 < b) (hn : ∑ i, n i ≤ K) (hk : 0 < K)
    (hr : 0 < R) (hbr : b ≤ √R) (u : V) :
    ((univ.filter fun v => K / √R < error D u v).card : ℝ) ≤ R := by
  let S := univ.filter (fun v => K / √R < error D u v)
  have he : ∑ _v ∈ S, K / √R ≤ ∑ v ∈ S, error D u v :=
    sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
  have hh := he.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)).trans (drift_total h hb hn u))
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hh
  apply le_of_mul_le_mul_right _ hk
  have ht := mul_le_mul_of_nonneg_right hbr (mul_nonneg hk.le (sqrt_nonneg R))
  change (S.card : ℝ) * K ≤ _
  linarith only [hh, ht, mul_nonneg hk.le hr.le,
    congrArg (fun z => K*z) (sq_sqrt hr.le)]

omit [Fintype V] in
lemma pair_total (u v : V) {x y z : ℝ} (h0 : |x - z| ≤ 8)
    (ht : ∀ i, |T i u v - D i u v| ≤ K/R)
    (he : y = x + ∑ i, T i u v) :
    |y-z| ≤ 8 + Fintype.card I * (K/R) + error D u v := by
  have hh (i : I) : |T i u v| ≤ K/R + |D i u v| :=
    sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub (T i u v) (D i u v)).trans (ht i))
  have hu := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ] at hu
  rw [he, add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add h0
    ((abs_sum_le_sum_abs _ _).trans hu)).trans (by unfold error; linarith))

end LinearArboricity.TagTest
