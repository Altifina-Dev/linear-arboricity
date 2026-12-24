import LinearArboricity.WaitingEscape

/-! Local scores for exit reservations, including the case when there are
too many returning edges for the prescribed part. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Terminal

variable {V : Type*} {k m r : ℕ}

def score (k m r : ℕ) := 2 * min m (k-r) - m

lemma score_le (k m r : ℕ) : score k m r ≤ k := by unfold score; omega

lemma score_pos (h : 0 < score k m r) : 0 < m ∧ r ≤ k := by
  unfold score at h
  omega

lemma score_first (hk : 0 < k) :
    (m : ℝ) * (1 - (m : ℝ)/(2*k)) ≤ score k m r + 2*(r : ℝ) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases h : m+r ≤ k
  · have hs : score k m r = m := by unfold score; omega
    rw [hs]
    exact le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (sub_le_self _ (by positivity))) (le_add_of_nonneg_right (by positivity))
  · have hs : 2 * (k : ℝ) ≤ score k m r + 2*(r : ℝ) + m := by
      exact_mod_cast (show 2*k ≤ score k m r + 2*r + m by unfold score; omega)
    rw [mul_sub, mul_one, ← mul_div_assoc]
    have he : (m : ℝ) - (score k m r + 2*(r : ℝ)) ≤ m*m/(2*(k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [sq_nonneg ((m : ℝ) - 2*k), mul_le_mul_of_nonneg_right hs hp.le]
    linarith only [he]

lemma score_second (hk : 0 < k) (hm : 0 < m) :
    (1 : ℝ) ≤ score k m r + ((m : ℝ)+r)/k := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases h : m+r ≤ k
  · have hs : 1 ≤ score k m r := by unfold score; omega
    exact (show (1 : ℝ) ≤ score k m r by exact_mod_cast hs).trans
      (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [le_div_iff₀ hp, one_mul]
    exact_mod_cast (show k ≤ m+r by omega)

theorem total_score (S : Finset V) (m r : V → ℕ) {η w : ℝ}
    (hk : 36 ≤ k) (hw : 0 ≤ w) (hη : 38 ≤ η*k)
    (hs : ∀ v ∈ S, 0 < m v)
    (hm : ∑ v ∈ S, (m v : ℝ) ≤ 2.01*k*w)
    (hr : ∑ v ∈ S, (r v : ℝ) ≤ 4*S.card)
    (he : η*k*w ≤ ∑ v ∈ S, (m v : ℝ)*(1 - (m v : ℝ)/(2*k))) :
    η/20*k*w ≤ ∑ v ∈ S, (score k (m v) (r v) : ℝ) := by
  have hk' : (36 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < k := by omega
  have hp' : (0 : ℝ) < k := by exact_mod_cast hp
  have h1 := he.trans (sum_le_sum (fun v _ => score_first (m := m v) (r := r v) hp))
  rw [sum_add_distrib, ← mul_sum] at h1
  have h2 := sum_le_sum (s := S) (fun v hv => score_second (r := r v) hp (hs v hv))
  rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, ← Body.sum_div, sum_add_distrib] at h2
  have h3 : ((∑ v ∈ S, (m v : ℝ)) + ∑ v ∈ S, (r v : ℝ)) / k ≤
      2.01*w + (S.card : ℝ)/9 := by
    rw [div_le_iff₀ hp']
    linarith only [hm, hr, mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) S.card)]
  linarith only [h1, h2, h3, hr, mul_le_mul_of_nonneg_right hη hw, hw]

end LinearArboricity.Terminal
