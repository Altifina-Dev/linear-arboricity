import LinearArboricity.WaitingVariance

/-! Escape of a small family in a group of final cost. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal
open Body Scale Waiting

variable {V : Type*} [Fintype V] {a f : V → ℝ} {w ε η k : ℝ}

lemma perturb (ha : ∀ v, 0 ≤ a v ∧ a v ≤ 1) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    (hua : ∑ v, a v ≤ 3/2*w) (huf : ∑ v, f v = w)
    (he : 0 < ε) (hv : ∑ v, (a v - f v)^2 ≤ ε^2*w) :
    ∑ v, (a v - f v)*(a v + f v) ≤ 3*ε*w := by
  have hs : ∑ v, (a v + f v)^2 ≤ 5*w := by
    have hh (v) : (a v + f v)^2 ≤ 2 * (a v + f v) := by
      have h := add_nonneg (ha v).1 (hf v).1
      linarith only [mul_le_mul_of_nonneg_right (add_le_add (ha v).2 (hf v).2) h]
    refine (sum_le_sum (s := univ) (fun v _ => hh v)).trans ?_
    rw [← mul_sum, sum_add_distrib, huf]
    linarith only [hua]
  have hh (v) : 2*ε*((a v - f v)*(a v + f v)) ≤
      (a v - f v)^2 + ε^2*(a v + f v)^2 := by
    linarith only [sq_nonneg ((a v - f v) - ε*(a v + f v))]
  have hl := sum_le_sum (s := univ) (fun v _ => hh v)
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hl
  exact le_of_mul_le_mul_left (by
    linarith only [hl, hv, mul_le_mul_of_nonneg_left hs (sq_nonneg ε)]) he

lemma escape (ha : ∀ v, 0 ≤ a v ∧ a v ≤ 1) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    (huf : ∑ v, f v = w) (he : 0 < ε) (he' : ε ≤ 1/2)
    (ht : 8*ε ≤ η) (hm : |(∑ v, a v) - w| ≤ ε*w)
    (hv : ∑ v, (a v - f v)^2 ≤ ε^2*w)
    (h : η*w ≤ ∑ v, f v * (1-f v)) :
    η/2*w ≤ ∑ v, a v * (1-a v) := by
  have hw : 0 ≤ w := huf ▸ sum_nonneg fun v _ => (hf v).1
  have hu : ∑ v, a v ≤ 3/2*w := by
    linarith only [(abs_le.mp hm).2, mul_le_mul_of_nonneg_right he' hw]
  have hh := perturb ha hf hu huf he hv
  have hid (v) : a v * (1-a v) = f v * (1-f v) + (a v - f v) -
      (a v - f v)*(a v + f v) := by ring
  simp_rw [hid]
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, huf]
  linarith only [h, hh, (abs_le.mp hm).1, mul_le_mul_of_nonneg_right ht hw]

lemma group_escape {m : V → ℕ} (hk : 0 < k)
    (hm : ∀ v, (m v : ℝ) ≤ 2*k) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    (huf : ∑ v, f v = w) (he : 0 < ε) (he' : ε ≤ 1/2)
    (ht : 8*ε ≤ η) (hs : |(∑ v, (m v : ℝ)/(2*k)) - w| ≤ ε*w)
    (hv : ∑ v, ((m v : ℝ)/(2*k) - f v)^2 ≤ ε^2*w)
    (h : η*w ≤ ∑ v, f v * (1-f v)) :
    η*k*w ≤ ∑ v, (m v : ℝ) * (1 - (m v : ℝ)/(2*k)) := by
  let a v := (m v : ℝ)/(2*k)
  have ha (v) : 0 ≤ a v ∧ a v ≤ 1 := by
    unfold a
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    rw [one_mul]
    exact hm v
  have hh := mul_le_mul_of_nonneg_left (escape ha hf huf he he' ht hs hv h)
    (by positivity : 0 ≤ 2*k)
  rw [mul_sum] at hh
  have hid (v) : 2*k*(a v * (1-a v)) = (m v : ℝ)*(1 - (m v : ℝ)/(2*k)) := by
    unfold a
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : 2*k ≠ 0)]
  simp_rw [hid] at hh
  linarith only [hh]

end LinearArboricity.Terminal
