import LinearArboricity.WaitingTraceFree

/-! Scale comparisons for the trace lemma using the strict real
threshold on the number of fragments in a path. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Trace

variable {d K N D : ℕ}

noncomputable def cycleBound (d : ℕ) := ⌊(d:ℝ)*(log d)^10⌋₊

lemma trace_counts (hd : 2 ≤ d) (K : ℕ) :
    cycleBound d+1 ≤ d^(K+12) ∧ 2*d^K+1 ≤ d^(K+12) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn : cycleBound d ≤ d^11 := by
    refine Nat.floor_le_of_le ?_
    rw [Nat.cast_pow,pow_succ' (d:ℝ) 10]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ d by omega))) ?_ _) hp.le
    linarith only [Real.log_le_sub_one_of_pos hp]
  constructor
  · refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < d) (show 12 ≤ K+12 by omega))
    rw [pow_succ]
    have := Nat.mul_le_mul_left (d^11) hd
    have := one_le_pow₀ (show 1 ≤ d by omega) (n := 11)
    omega
  · rw [pow_add]
    have hh := Nat.mul_le_mul_left (d^K) ((Nat.pow_le_pow_left hd 12) :
      2^12 ≤ d^12)
    have := one_le_pow₀ (show 1 ≤ d by omega) (n := K)
    omega

lemma cost_floor (hN : N+1 ≤ d^K) (hD : D+1 ≤ d^K)
    (hd : 2 ≤ d) (hl : 600*(1+7*(K:ℝ)) ≤ log d) :
    cost N D ⌊log d ^ 3⌋₊ ≤ exp (-(2/3)*(log d)^3) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : 600 ≤ log d := by linarith only [hl,Nat.cast_nonneg (α := ℝ) K]
  have h1 : (N:ℝ)+1 ≤ (d:ℝ)^K := by exact_mod_cast hN
  have h2 : (D:ℝ)+1 ≤ (d:ℝ)^K := by exact_mod_cast hD
  have h3 : (2:ℝ) ≤ d := by exact_mod_cast hd
  refine le_trans (b := d * ((d:ℝ)^K)^5 * ((d:ℝ)^K)^2 * (1/2)^⌊log d ^ 3⌋₊)
    (by unfold cost; gcongr) ?_
  rw [← Real.log_le_iff_le_exp (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,one_div,Real.log_inv]
  push_cast
  have hh : 600*(1+7*(K:ℝ))*log d ≤ (log d)^3 := by
    refine (mul_le_mul_of_nonneg_right hl (by linarith only [he])).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ (by linarith only [he]) (by decide)
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 600) he 3
  have hv := mul_le_mul_of_nonneg_right log_two (Nat.cast_nonneg (α := ℝ) ⌊log d ^ 3⌋₊)
  linarith only [hh,hv,hu,Nat.lt_floor_add_one (log d ^ 3)]

end LinearArboricity.Terminal.Trace
