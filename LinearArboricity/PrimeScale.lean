import LinearArboricity.PrimeBinned

/-! A fixed, sufficiently large separation cost works uniformly
for the primed case by choosing a correspondingly small upper
bound on the initial blocked fraction. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Splitting Potential Scale Terminal

variable {p k l m n z r : ℕ} {η : ℝ}

lemma powers (hp : Pool.Large p) (hz : z ≤ L2 p)
    (hz' : ∃ t : ℕ, z = 2^t) (hk : p ≤ 8*k) (hk' : ∃ t : ℕ, k = 2^t) :
    ∃ l j : ℕ, k = 2^l*(2^j*z) ∧ L2 p ^ 2/2 ≤ (↑(2^j*z : ℕ) : ℝ) ∧
      (↑(2^j*z : ℕ) : ℝ) ≤ L2 p^2 := by
  let a := Nat.log 2 ⌊L2 p ^ 2⌋₊
  let b : ℕ := 2^a
  have hb : (b:ℝ) ≤ L2 p^2 := by
    apply Nat.le_floor_iff (by positivity : 0 ≤ L2 p^2) |>.mp
    exact Nat.pow_log_le_self _ (Nat.floor_pos.mpr (one_le_pow₀ hp.regular.one)).ne'
  have ha : L2 p ^ 2/2 ≤ (b:ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊L2 p ^ 2⌋₊
    change ⌊L2 p ^ 2⌋₊ < 2^(a+1) at hh
    rw [pow_succ 2 a] at hh
    exact (Nat.floor_lt (by positivity : 0 ≤ L2 p^2)).mp hh |>.le.trans_eq
      (by rw [Nat.cast_mul,Nat.cast_ofNat])
  have hc : L2 p^3 ≤ (p:ℝ) := (pow_le_pow_right₀ hp.regular.one
    (by decide : 3 ≤ 5000)).trans (hp.separate.trans (Payment.four_le hp))
  have hk'' : (p:ℝ) ≤ 8*k := by exact_mod_cast hk
  have hbk : b ≤ k := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [pow_succ'] at hc
    linarith only [hb,hc,hk'',mul_le_mul_of_nonneg_right hp.regular.scale (sq_nonneg (L2 p))]
  have hzb : z ≤ b := by
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [hz,ha,mul_le_mul_of_nonneg_right hp.regular.scale hp.regular.pos.le,
      hp.regular.pos]
  obtain ⟨i,rfl⟩ := hk'
  obtain ⟨j,rfl⟩ := hz'
  have hi : a ≤ i := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbk
  have hj : j ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hzb
  refine ⟨i-a,a-j,?_⟩
  rw [← pow_add,Nat.sub_add_cancel hj,← pow_add,Nat.sub_add_cancel hi]
  exact ⟨rfl,ha,hb⟩

lemma alpha (hz : 1 ≤ (z:ℝ)) (ht : 100000*(z:ℝ) ≤ log p)
    (he : η ≤ 1/(4096*z)) :
    8*η + 160/log p ≤ 1/(128*z) := by
  have hu : 0 < (z:ℝ) := by linarith
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8))
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 160) (by positivity) ht)).trans ?_
  field_simp
  norm_num

lemma excess_bound (hp : Pool.Large p) (hd : Transfer.Large r p)
    (ht : 100000*(z:ℝ) ≤ log p) (hm : L2 p^2/2 ≤ m) :
    4*(excess p:ℝ)*z ≤ m := by
  have hh : (excess p:ℝ) ≤ 2*log p^75 := by
    unfold excess
    linarith only [Nat.ceil_lt_add_one (pow_nonneg hd.pos.le 75),
      one_le_pow₀ hp.growth.log_degree.le (n := 75)]
  have he : log p ^ 76 ≤ L2 p :=
    (pow_le_pow_right₀ hp.growth.log_degree.le (by decide : 76 ≤ 5000)).trans hp.sizes.log_le
  rw [pow_succ] at he
  have hl : L2 p ≤ (m:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hp.regular.scale hp.regular.pos.le,
      hp.regular.pos,hm]
  linarith only [hl,he,mul_le_mul_of_nonneg_right ht (pow_nonneg hd.pos.le 75),
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) z),
    mul_nonneg (pow_nonneg hd.pos.le 75) (Nat.cast_nonneg (α := ℝ) z)]

lemma critical_room (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hz : 1 ≤ (z:ℝ)) (ht : 100000*(z:ℝ) ≤ log p) (he : η ≤ 1/(4096*z))
    (hm : L2 p^2/2 ≤ m) (hj : (l:ℝ) ≤ 10*log p) (hn : m = n*z) :
    2*(excess p:ℝ) + 2*(blockedBound η p l * m) ≤ n := by
  have ha : blockedBound η p l ≤ 1/(128*z) :=
    (add_le_add_left (toll_le hd hj) _).trans (alpha hz ht he)
  have hz' : 0 < (z:ℝ) := by linarith
  have hh := (le_div_iff₀ (by positivity : 0 < 128*(z:ℝ))).mp ha
  have hw : (m:ℝ) = n*z := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ hz'
  rw [← hw]
  linarith only [excess_bound hp hd ht hm,
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) m),Nat.cast_nonneg (α := ℝ) m]

end LinearArboricity.Payment.Prime
