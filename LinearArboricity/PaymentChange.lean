import LinearArboricity.PaymentOrder

/-! Scale change for §12.1. The ambient degree includes the two
possible receiver edges. At this smaller degree, all balls used by
the primed split still fit the sparsity tests of the original pool. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}


open Filter

def Narrow (d : ℕ) := 400 * (25 * base d ^ 4)^33 ≤ log d

lemma eventually_narrow : ∃ D : ℕ, ∀ d ≥ D, Narrow d := by
  obtain ⟨A,hA⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop 132 (by norm_num : (0:ℝ) < 1)).def
      (show 0 < 1 / (400 * (25:ℝ)^33) by positivity))
  obtain ⟨D,hD⟩ := exists_nat_gt (exp (max A 1))
  refine ⟨D,fun d hd => ?_⟩
  have hh := hD.trans_le (show (D:ℝ) ≤ d by exact_mod_cast hd)
  obtain ⟨ha,hl⟩ := max_lt_iff.mp
    ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hh)).mpr hh)
  have h := hA _ ha.le
  simp only [Real.norm_eq_abs, Real.rpow_ofNat, Real.rpow_one,
    abs_of_nonneg (zero_le_one.trans hl.le),
    abs_of_nonneg (show 0 ≤ log (log d) ^ 132 by positivity)] at h
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
  unfold Narrow base
  rw [mul_pow,← pow_mul,← mul_assoc,mul_comm]
  exact h

variable (b : Setup V)

def size := 2*b.n + 2

lemma floor_size : L4 b.d ^ 10 ≤ b.n :=
  (Stage.minimum_bound _).trans (Nat.cast_le.mpr
    (by have := b.schedule.remainder.1; omega))

lemma floor_n : L4 b.d ≤ b.n := minimum_four b.large
  (by have := b.schedule.remainder.1; omega)

lemma floor_degree : L4 b.d ≤ size b :=
  (floor_n b).trans (Nat.cast_le.mpr (by unfold size; omega))

lemma positive_size : 1 < (size b:ℝ) := by
  exact_mod_cast (show 1 < size b by unfold size; omega)

lemma high_size : (size b:ℝ) ≤ L4 b.d^11 := by
  have hh : (b.n:ℝ) < 3*(Stage.minimum b.d:ℝ) := by exact_mod_cast b.schedule.remainder.2
  have hl := one_le_pow₀ (n := 10) b.large.one
  have hs := mul_le_mul_of_nonneg_right (small_constant b.large)
    (pow_nonneg b.large.pos.le 10)
  unfold size
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ']
  linarith only [hh,hl,hs,Stage.minimum_lt b.large.costs]

lemma small_size : size b ≤ b.d := by
  exact_mod_cast (high_size b).trans (power_four b.large (by decide))

lemma low_log : base b.d ^ 4 ≤ log (size b) := by
  rw [Real.le_log_iff_exp_le (zero_lt_one.trans (positive_size b))]
  exact le_trans (Nat.le_ceil _) (floor_degree b)

lemma low_one : 1 ≤ log (size b) :=
  (one_le_pow₀ b.large.sizes.base_one).trans (low_log b)

lemma high_log : log (size b) ≤ 25 * base b.d ^ 4 := by
  have hh := Real.log_le_log (zero_lt_one.trans (positive_size b))
    ((high_size b).trans (pow_le_pow_left₀ b.large.pos.le (b.large.sizes.round 4) 11))
  rw [Real.log_pow,Real.log_pow,Scale.E,Real.log_exp] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh,one_le_pow₀ (n := 4) b.large.sizes.base_one]

lemma log_ratio (h : Narrow b.d) : 400 * log (size b)^33 ≤ log b.d :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (low_one b))
    (high_log b) _) (by norm_num)).trans h

lemma two_compare (h : Narrow b.d) : L2 (size b)^14 ≤ L2 b.d := by
  have hh : log (size b)^4 ≤ log b.d := by
    have hu := pow_le_pow_right₀ (low_one b) (by decide : 4 ≤ 33)
    linarith only [hu,log_ratio b h,one_le_pow₀ (n := 33) (low_one b)]
  have hl := Real.log_le_log (pow_pos (zero_lt_one.trans_le (low_one b)) 4) hh
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hn := Real.log_nonneg (low_one b)
  unfold L2 Scale.E base
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  nlinarith only [pow_le_pow_left₀ (by positivity) hl 2,sq_nonneg (log (log (size b)))]

lemma ball_size (h : Narrow b.d) : (((size b + 1)^radius (size b) : ℕ):ℝ) ≤
    (b.d:ℝ)^(0.01:ℝ) := by
  have hp := positive_size b
  have hp' : 2 ≤ size b := by unfold size; omega
  have hh : size b + 1 ≤ size b ^ 2 := by nlinarith
  have hr : (radius (size b):ℝ) ≤ 2*log (size b)^32 := by
    have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ log (size b)^32)
    unfold radius
    linarith only [hu, one_le_pow₀ (n := 32) (low_one b)]
  refine le_trans (Nat.cast_le.mpr (Nat.pow_le_pow_left hh _)) ?_
  rw [← pow_mul,Nat.cast_pow, Real.rpow_def_of_pos b.large.regular.dpos,
    ← Real.log_le_iff_le_exp (by positivity),Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  have hl := mul_le_mul_of_nonneg_right hr (zero_le_one.trans (low_one b))
  have hs := log_ratio b h
  rw [show 33 = 32+1 by rfl,pow_succ] at hs
  linarith only [hl,hs]

end LinearArboricity.Payment.Prime
