import LinearArboricity.LoadRanges

/-! The numerical hypotheses of Table 1 hold uniformly over all remainders. -/

open Real

namespace LinearArboricity.Scale

open Cycles

variable {d : ℕ} {d' θ : ℝ}

structure Ready (d : ℕ) (θ : ℝ) : Prop where
  growth : Growth 300 d
  error : 40000 ≤ θ * base d

theorem ready_eventually (hθ : 0 < θ) : ∃ D : ℕ, ∀ d ≥ D, Ready d θ := by
  obtain ⟨A, hA⟩ := eventually_growth 300
  obtain ⟨B, hB⟩ := exists_nat_gt (exp (exp (40000 / θ)))
  refine ⟨max A B, fun d hd => ?_⟩
  obtain ⟨ha, hb⟩ := max_le_iff.mp hd
  refine ⟨hA d ha, ?_⟩
  have he := hB.trans_le (show (B : ℝ) ≤ d by exact_mod_cast hb)
  have hl := (Real.lt_log_iff_exp_lt (lt_trans zero_lt_one (hA d ha).degree)).mpr he
  rw [mul_comm, ← div_le_iff₀ hθ]
  exact ((Real.lt_log_iff_exp_lt (lt_trans zero_lt_one (hA d ha).log_degree)).mpr hl).le

theorem Ready.large (h : Ready d θ) : 100 ≤ log d := by
  have hh : base d < log d :=
    lt_of_le_of_lt (Real.log_le_sub_one_of_pos (lt_trans zero_lt_one h.growth.log_degree))
      (sub_lt_self _ zero_lt_one)
  have hs := h.growth.log_log
  norm_num at hs
  linarith only [hs, hh]

theorem Ready.sizes (h : Ready d θ) (ht : 0 < θ)
    (lo : L4 d ≤ d') (hi : d' ≤ d) :
    Sizes d θ (tau d) (L2 d) d' := by
  have g := h.growth
  have grow {x y : ℝ} (hx : 1 ≤ x) (hxy : x ^ 300 ≤ y) : x ≤ y := by
    exact le_trans (by simpa using pow_le_pow_right₀ hx (by decide : 1 ≤ 300)) hxy
  have hl := g.log_degree.le
  have hl2 := grow hl g.log_le
  have hh2 := hl.trans hl2
  have hl3 := grow hh2 g.two_le
  have hh3 := hh2.trans hl3
  have hl4 := grow hh3 g.three_le
  have hh4 := hh3.trans hl4
  have hd := grow hh4 g.four_le
  have hw := hl2.trans hl3
  have hq := hw.trans (hl4.trans lo)
  have pp := lt_trans zero_lt_one g.log_degree
  have p3 := pp.trans_le hw
  have he : 100 * log d ^ 201 ≤ L4 d := by
    have hh := mul_le_mul h.large (pow_le_pow_left₀ (lt_trans zero_lt_one g.log_degree).le hw 201)
      (by positivity) (lt_trans zero_lt_one g.log_degree).le
    apply le_trans hh
    refine le_trans (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ L3 d ^ 201)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hh3 (by decide : 202 ≤ 300)).trans g.three_le
  have hp := lt_trans zero_lt_one (show 1 < L3 d from lt_of_lt_of_le g.log_degree hw)
  have hbase := g.base_one
  have hlt : base d ≤ log d :=
    (Real.log_le_sub_one_of_pos pp).trans (sub_le_self _ zero_le_one)
  have hlog : base d ≤ log d' := Real.log_le_log (lt_trans zero_lt_one g.log_degree) hq
  refine ⟨le_trans (by linarith only [h.large] : 2 ≤ log d) (hq.trans hi), hl, hbase.trans hlog,
    by unfold tau; positivity, ?_, hh2, ?_, ?_, he.trans lo, hi,
    h.error.trans (mul_le_mul_of_nonneg_left hlt ht.le),
    h.error.trans (mul_le_mul_of_nonneg_left (hlt.trans hl2) ht.le),
    h.error.trans (mul_le_mul_of_nonneg_left hlog ht.le)⟩
  · exact div_le_one_of_le₀ (one_le_pow₀ hh3) (by positivity)
  · exact (pow_le_pow_right₀ hh2 (by decide : 260 ≤ 300)).trans (g.two_le.trans (hl4.trans hd))
  · rw [tau, div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    have hb : (L3 d ^ 8) ^ 2 ≤ L4 d := by
      rw [← pow_mul]
      exact (pow_le_pow_right₀ hh3 (by decide : 8 * 2 ≤ 300)).trans g.three_le
    exact (mul_le_mul he hb (sq_nonneg _) (zero_le_one.trans hh4)).trans (by
      rw [← sq]
      exact (pow_le_pow_right₀ hh4 (by decide : 2 ≤ 300)).trans g.four_le)

end LinearArboricity.Scale
