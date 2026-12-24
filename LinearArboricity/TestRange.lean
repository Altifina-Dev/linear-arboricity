import LinearArboricity.TagTests

/-! A common local lemma budget. We use a polynomial allowance per
bit. With this choice the ordinary tests and the cut tests can share
the same bounds in the terminal and earlier levels. -/

open Real

namespace LinearArboricity.Fragments

variable {d k s R b r H N n : ℝ}

noncomputable def allowance (d : ℝ) := 1 / d^10

structure Range (R d : ℝ) : Prop where
  large : 100 ≤ R
  power : R^10 ≤ d
  log : 1000*Real.log d ≤ R

theorem Range.one (h : Range R d) : 1 ≤ R := by linarith only [h.large]

theorem Range.high (h : Range R d) : R ≤ d := by
  refine le_trans ?_ h.power
  simpa using pow_le_pow_right₀ h.one (show 1 ≤ 10 by decide)

theorem Range.dpos (h : Range R d) : 0 < d := zero_lt_one.trans_le (h.one.trans h.high)

theorem Range.cost (h : Range R d) (hn : 0 ≤ n) (hu : N*n ≤ exp (R/8)) :
    Cost N n R (allowance d / 8) (allowance d) := by
  have hd := h.dpos
  refine ⟨hn,by unfold allowance; positivity,by unfold allowance; positivity,?_⟩
  apply (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans
  rw [← exp_add,allowance,← Real.le_log_iff_exp_le (by positivity),log_div (by positivity)
    (by norm_num),log_div (by norm_num) (by positivity),log_pow,log_one]
  push_cast
  linarith only [h.large,h.log,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]

theorem Range.row (h : Range R d) {x y : ℝ}
    (hy : R ≤ y) (hx : x ≤ 4*s*d^2) (he : s ≤ y*(8*d^3)) :
    4*(1+2*x*allowance d) ≤ y := by
  have hd := h.dpos
  have hp := h.one.trans hy
  have hh : 512 ≤ d^5 := by
    have hu := h.large.trans h.high
    exact (by norm_num : (512 : ℝ) ≤ 100^5).trans (pow_le_pow_left₀ (by norm_num) hu _)
  have hc : x ≤ 4*(y*(8*d^3))*d^2 := by exact hx.trans (by gcongr)
  have hu : 16*x*allowance d ≤ y := by
    rw [allowance,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    calc
      _ ≤ 16*(4*(y*(8*d^3))*d^2) := by gcongr
      _ = y * d^5 * 512 := by ring
      _ ≤ y * d^5 * d^5 := mul_le_mul_of_nonneg_left hh
        (mul_nonneg (by linarith only [hp]) (by positivity))
      _ = _ := by ring
  linarith only [hu,h.large,hy]

theorem Range.rate (h : Range R d) (hs : R^5 ≤ s) (hb : 0 < b) (hu : b ≤ R) :
    R ≤ s/(4*b*R^2) ∧ s ≤ s/(4*b*R^2)*(8*d^3) := by
  have hr := zero_lt_one.trans_le h.one
  have hd := h.dpos
  have hx : 0 ≤ s := (by positivity : 0 ≤ R^5).trans hs
  have hh : 4*b*R^2 ≤ 4*R*R^2 := by gcongr
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ R*(4*R*R^2) := by gcongr
      _ = 4*R^4 := by ring
      _ ≤ R*R^4 := by gcongr; linarith only [h.large]
      _ = R^5 := by ring
      _ ≤ s := hs
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hx
    apply hh.trans
    have := h.high
    calc
      _ ≤ 8*d*d^2 := by gcongr; norm_num
      _ = _ := by ring

theorem Range.scalar (h : Range R d) (hs : R^5 ≤ s) (hb : 0 < b) (hu : b ≤ R)
    (hk : k ≤ d) :
    R ≤ s/(2*b*R^2) ∧ 4*(1 + 2*(2*s*(2*k))*allowance d) ≤ s/(2*b*R^2) := by
  obtain ⟨hl,hh⟩ := h.rate hs hb hu
  have hd := h.dpos
  have hr := zero_lt_one.trans_le h.one
  have hx : 0 ≤ s := (by positivity : 0 ≤ R^5).trans hs
  have he : s/(4*b*R^2) ≤ s/(2*b*R^2) := by gcongr; norm_num
  refine ⟨hl.trans he,(h.row hl ?_ hh).trans he⟩
  rw [show 2*s*(2*k) = 4*s*k by ring]
  exact mul_le_mul_of_nonneg_left (hk.trans (le_self_pow₀ (h.one.trans h.high)
    (by decide : 2 ≠ 0))) (by positivity)

theorem Range.pair (h : Range R d) (hs : R^5 ≤ s) (hb : 0 < b) (hu : b ≤ R) :
    R ≤ s/(4*b*R^2) ∧ 4*(1 + 2*(4*s)*allowance d) ≤ s/(4*b*R^2) := by
  obtain ⟨hl,hh⟩ := h.rate hs hb hu
  have hr := zero_lt_one.trans_le h.one
  have hx : 0 ≤ s := (by positivity : 0 ≤ R^5).trans hs
  exact ⟨hl,h.row hl (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (h.one.trans h.high))) hh⟩

end LinearArboricity.Fragments
