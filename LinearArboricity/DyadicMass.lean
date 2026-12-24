import LinearArboricity.Growth

/-! A finite majorant for the initial potential in §9.2.1. -/

open Finset Real

namespace LinearArboricity.Potential

variable {s n m : ℕ} {d L σ : ℝ}

theorem overhead (h : s ≤ m) :
    ((m : ℝ) + 1)^(3*s) ≤ (((s : ℝ) + 1)^3 * exp 3)^m := by
  let t := (m : ℝ) / (s+1)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : (m : ℝ)+1 ≤ (s+1)*exp t := by
    calc
      _ ≤ ((s : ℝ)+1)*(t+1) := by
        rw [mul_add,mul_one,show ((s : ℝ)+1)*t = m by unfold t; field_simp]
        linarith [(Nat.cast_nonneg (α := ℝ) s)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
  have hs : (s : ℝ)*t ≤ m := by
    apply le_trans (b := ((s : ℝ)+1)*t)
    · gcongr; exact le_add_of_nonneg_right zero_le_one
    · unfold t
      exact le_of_eq (by field_simp)
  have hh : ((m : ℝ)+1)^s ≤ ((s : ℝ)+1)^m * exp m := by
    apply le_trans (pow_le_pow_left₀ (by positivity) he s)
    rw [mul_pow,← exp_nat_mul]
    exact mul_le_mul (pow_le_pow_right₀ (by simp) h) (exp_le_exp.mpr hs)
      (exp_pos _).le (by positivity)
  rw [Nat.mul_comm 3 s, pow_mul, mul_pow, ← pow_mul ((s : ℝ)+1), Nat.mul_comm 3 m, pow_mul,
    ← exp_nat_mul, mul_comm (m : ℝ)]
  simpa only [mul_pow, ← exp_nat_mul,Nat.cast_ofNat] using
    pow_le_pow_left₀ (by positivity) hh 3

theorem dyadic_mass (n : ℕ) :
    (∑ i ∈ range n, (1/2 : ℝ)^(i+1)) ≤ 1 := by
  suffices (∑ i ∈ range n, (1/2 : ℝ)^(i+1)) + (1/2 : ℝ)^n = 1 from
    le_trans (le_add_of_nonneg_right (by positivity)) this.le
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith

theorem sparse_mass (hs : 1 ≤ s) (n : ℕ) :
    ∑ i ∈ Icc s n, (1/2 : ℝ)^i ≤ 1 := by
  apply le_trans (b := ∑ i ∈ Icc 1 n, (1/2 : ℝ)^i)
  · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc hs le_rfl) (by intros; positivity)
  apply le_trans _ (dyadic_mass n)
  exact le_of_eq (sum_bij' (fun i _ => i-1) (fun i _ => i+1)
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp)
    (by intro i hi; rw [Nat.sub_add_cancel (mem_Icc.mp hi).1]))

end LinearArboricity.Potential
