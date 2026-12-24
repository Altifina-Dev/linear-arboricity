import LinearArboricity.WaitingAsPath

/-! Probability budgets for the real passage and child-cycle exclusions. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free
open LocalLemma Sequence Trace Directions Transfer Protect

variable {K d B m N l t : ℕ}

lemma log_control (hd : Transfer.Large K d) :
    300*(1+7*(K:ℝ)) ≤ log d := by
  let z := log (log d)
  have he := hd.growth.log_log
  unfold Scale.base at he
  rw [Nat.cast_add] at he
  have hr : (10000:ℝ) ≤ r0 := by exact_mod_cast (show 10000 ≤ r0 by decide)
  have hz : (20000:ℝ) ≤ z := by
    unfold z
    linarith only [he,hr,Nat.cast_nonneg (α := ℝ) K]
  have hp : 0 < z := by linarith only [hz]
  have hh : (z/2)^2 ≤ log d := by
    have hu := pow_le_pow_left₀ (by positivity : 0 ≤ z/2)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (z/2))) 2
    rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(z/2)=z by norm_num; ring] at hu
    exact hu.trans_eq (Real.exp_log hd.pos)
  change 2*((K:ℝ)+r0)+1 ≤ z at he
  linarith only [he,hr,hz,hh,mul_le_mul_of_nonneg_right hz hp.le]

lemma discount (hd : Transfer.Large K d) (hb : B ≤ 4*K)
    {w : ℝ} (hw : w ≤ exp (-(2/3)*(log d)^3)) :
    (d:ℝ)^B * w ≤ 1/4 := by
  have hb' : (B:ℝ)+1 ≤ log d := by
    have h : (B:ℝ) ≤ 4*K := by exact_mod_cast hb
    linarith only [h,log_control hd,Nat.cast_nonneg (α := ℝ) K]
  have h4 : (4:ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d from le_trans (by decide) hd.cover.degree)
  refine (mul_le_mul_of_nonneg_left hw (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [le_div_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  have he : (d:ℝ)^B = exp (B*log d) := by rw [Real.exp_nat_mul,Real.exp_log hd.cover.pos]
  rw [he,← Real.exp_add,show (d:ℝ) = exp (log d) from (Real.exp_log hd.cover.pos).symm,
    ← Real.exp_add,Real.exp_le_one_iff]
  rw [Real.exp_log hd.cover.pos]
  linarith only [mul_le_mul_of_nonneg_right hb' hd.pos.le,
    mul_le_mul_of_nonneg_right hd.log (sq_nonneg (log d)),sq_nonneg (log d)]

lemma trace_budget (hd : Transfer.Large K d) (hN : N+1 ≤ d^K) (hm : 2*m+1 ≤ d^K)
    (ht : (log d)^3 ≤ t) :
    cost N (2*m) t + N * cost N (2*m) t ≤ 1/4 := by
  have hu := cost_le hN hm (le_trans (by decide) hd.cover.degree) (log_control hd) ht
  have he : (N:ℝ)+1 ≤ (d:ℝ)^K := by exact_mod_cast hN
  rw [add_comm,← add_one_mul]
  exact (mul_le_mul_of_nonneg_right he (by unfold cost; positivity)).trans (discount hd (by omega) hu)

lemma decay (hl : (log d)^3 ≤ l) : (1/2:ℝ)^l ≤ exp (-(2/3)*(log d)^3) := by
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,one_div,Real.log_inv]
  linarith only [hl,mul_le_mul_of_nonneg_right log_two (Nat.cast_nonneg (α := ℝ) l),
    Nat.cast_nonneg (α := ℝ) l]

lemma passage_budget (hd : Transfer.Large K d) (hk : 0 < K) (hm : 2*m+1 ≤ d^K)
    (hl : (log d)^3 ≤ l) :
    (1/2 : ℝ)^(4*l) + m*((2*(m*((m+1)*(4 : ℝ)))*5^l)*(1/2)^(4*l)) ≤ 1/4 := by
  let D := (d:ℝ)^K
  have hu : (m:ℝ)+1 ≤ D := by
    unfold D
    exact_mod_cast (show m+1 ≤ d^K by omega)
  have hv : (9:ℝ) ≤ D := by
    have h : (9:ℝ) ≤ d := by exact_mod_cast (show 9 ≤ d from le_trans (by decide) hd.cover.degree)
    exact h.trans (by simpa using pow_le_pow_right₀ hd.one hk)
  have hh : (1:ℝ)+8*m*m*(m+1) ≤ D^4 := by
    have ha : (m:ℝ) ≤ D := le_trans (le_add_of_nonneg_right zero_le_one) hu
    have h1 : 8*(m:ℝ)*m*(m+1) ≤ 8*D*D*D := by gcongr
    have h2 := mul_le_mul_of_nonneg_right hv (pow_nonneg (by linarith only [hv] : 0 ≤ D) 3)
    have h3 := one_le_pow₀ (by linarith only [hv] : 1 ≤ D) (n := 3)
    linarith only [h1,h2,h3]
  have hs : (1/2:ℝ)^(4*l) ≤ (1/2:ℝ)^l := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have ht : (5:ℝ)^l * (1/2)^(4*l) ≤ (1/2)^l := by
    rw [pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  calc
    _ = (1/2:ℝ)^(4*l) + (8*(m:ℝ)*m*(m+1))*(5^l*(1/2)^(4*l)) := by ring
    _ ≤ (1/2:ℝ)^l + (8*(m:ℝ)*m*(m+1))*(1/2)^l :=
      add_le_add hs (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = ((1:ℝ)+8*m*m*(m+1))*(1/2)^l := by ring
    _ ≤ D^4*(1/2)^l := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ 1/4 := by
      unfold D
      rw [← pow_mul]
      exact discount hd (by omega) (decay hl)

end LinearArboricity.Terminal.Free
