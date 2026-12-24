import LinearArboricity.TestRange
import LinearArboricity.CutBatch

/-! The two large sets of tests. Family tests use the minimum weight
per expander. Cut tests use the sum over all vector sizes. -/

open Real

namespace LinearArboricity.Fragments

variable {d k s R b r H N n t : ℝ}

theorem Range.family (h : Range R d) (hk : 1 ≤ k) (hkd : k ≤ d)
    (hb : 1 ≤ b) (hr : 1 ≤ r) (hu : r ≤ R)
    (hs : d*r ≤ s*R) :
    R ≤ b*s/(8*r*√k) ∧
    4*(1 + 2*(4*k*s)*allowance d) ≤ b*s/(8*r*√k) := by
  have hd := h.dpos
  have hp := zero_lt_one.trans_le h.one
  have hp' := zero_lt_one.trans_le hr
  have hk' := zero_lt_one.trans_le hk
  have hx : 0 ≤ s := nonneg_of_mul_nonneg_left
    ((by positivity : 0 ≤ d*r).trans hs) hp
  have hh : 8*R^2 ≤ √d := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = 64*R^4 := by ring
      _ ≤ R*R^4 := by gcongr; linarith only [h.large]
      _ = R^5 := by ring
      _ ≤ R^10 := pow_le_pow_right₀ h.one (by decide)
      _ ≤ d := h.power
  have hg : R ≤ b*s/(8*r*√k) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = 8*R^2 * √k * r := by ring
      _ ≤ √d*√d*r := by gcongr
      _ = d*r := by rw [Real.mul_self_sqrt hd.le]
      _ ≤ s*R := hs
      _ ≤ b*s*R := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hx hb) hp.le
  have hd' := h.one.trans h.high
  have hd2 : d ≤ d^2 := le_self_pow₀ hd' (by decide)
  have hr' := hu.trans h.high
  have hk2 : √k ≤ d := (Real.sqrt_le_sqrt hkd).trans (Real.sqrt_le_left hd.le |>.mpr hd2)
  refine ⟨hg,h.row (s := s) hg ?_ ?_⟩
  · rw [show 4*k*s = 4*s*k by ring]
    exact mul_le_mul_of_nonneg_left (hkd.trans hd2) (by positivity)
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ s*(8*d*d^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul (by gcongr) (hk2.trans hd2) (by positivity) (by positivity)) hx
      _ = s*(8*d^3) := by ring
      _ ≤ b*s*(8*d^3) := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hx hb)
        (by positivity)

open Cut

theorem Range.cut (h : Range R d) (hk : 0 ≤ k) (hkd : k ≤ d)
    (hr : 1 ≤ r) (hu : r^22 ≤ R) (ht : R^4 ≤ √t) (l : ℕ) (hl : 0 < l) :
    testWeight r t l ≤ exp (-(1+2*(2*(r*l*√t)*(2*k))*allowance d)) := by
  have hd := h.dpos
  have hp := zero_lt_one.trans_le h.one
  have hr' := zero_lt_one.trans_le hr
  have hh : r ≤ d := (le_self_pow₀ hr (by decide : 22 ≠ 0)).trans (hu.trans h.high)
  have hg : R ≤ l*√t/r^22 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ R*R := by gcongr
      _ = R^2 := by ring
      _ ≤ R^4 := pow_le_pow_right₀ h.one (by decide)
      _ ≤ √t := ht
      _ ≤ l*√t := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hl)
  have he : 4*(1+2*(2*(r*l*√t)*(2*k))*allowance d) ≤ l*√t/r^22 := by
    apply h.row (s := l*√t) hg
    · rw [show 2*(r*l*√t)*(2*k) = 4*(l*√t)*(r*k) by ring,sq d]
      gcongr
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hu.trans h.high).trans ((le_self_pow₀ (h.one.trans h.high)
        (by decide : 3 ≠ 0)).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have ht' : √2 ≤ exp 1 :=
    (show √2 ≤ (2:ℝ) from (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)).trans
      (by linarith only [Real.add_one_le_exp 1])
  unfold testWeight
  apply (mul_le_mul_of_nonneg_right ht' (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [he,hg,h.large]

end LinearArboricity.Fragments
