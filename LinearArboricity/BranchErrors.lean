import LinearArboricity.InitialRoom

/-! Error propagation along a branch of the coarse splits.
The new blocked neighbors in one round contribute at most four.
An additive error of two in a count contributes at most eight
after all further splits. -/

open Real

namespace LinearArboricity.Splitting
open Scale

variable {a b k n t x y z : ℝ} {d K j : ℕ}

theorem inherit_low (hl : 1/4 ≤ a) (hu : a ≤ 3/4)
    (hn : k - 8 ≤ n) (hy : a*n - 2 ≤ y) : a*k - 8 ≤ y := by
  linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ a by linarith only [hl]),hu,hy]

theorem inherit_high (hl : 1/4 ≤ a) (hu : a ≤ 3/4)
    (hn : n ≤ k + 8) (hy : y ≤ a*n + 2) : y ≤ a*k + 8 := by
  linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ a by linarith only [hl]),hu,hy]

theorem inherit_fraction (hx : 1000 ≤ x) (hl : 1/4 ≤ a)
    (hb : 0 ≤ b) (hu : b ≤ 1) (hn : x^1100 ≤ n) (ht : t ≤ b*n)
    (hy : a*n-2 ≤ y) (hz : z ≤ a*t + n/x^2 + 4) :
    z ≤ (b + 16/x^2)*y := by
  have hp : 0 < x := by linarith only [hx]
  have hh : 16/x^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith only [hx])
  have hl' : 10 ≤ n/x^2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ hn
    apply le_trans (mul_le_mul_of_nonneg_right (by linarith : 10 ≤ x) (sq_nonneg _))
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have he := mul_le_mul_of_nonneg_left hy (show 0 ≤ b + 16/x^2 by positivity)
  have hw := mul_le_mul_of_nonneg_left ht (show 0 ≤ a by linarith only [hl])
  have ha := mul_le_mul_of_nonneg_right hl (show 0 ≤ n/x^2 by linarith only [hl'])
  have hf : 16/x^2*(a*n) = 16*a*(n/x^2) := by ring
  linarith only [hz,hh,hl',he,hw,ha,hu,hf]

theorem inherit_out (hx : 1000 ≤ x) (hl : 1/4 ≤ a) (hu : a ≤ 3/4)
    (ht : 0 ≤ t) (hk : k ≤ 2)
    (hn : n ≤ k*t + 16*x^199) (hy : y ≤ (a+2/x^2)*n + x^199) :
    y ≤ (k + 16/x^2)*(a*t) + 16*x^199 := by
  have hp : 0 < x := by linarith
  have hv : 0 ≤ 2/x^2 := by positivity
  have hw : 2/x^2 ≤ 1/16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hx]
  have ha : 0 ≤ a + 2/x^2 := by linarith only [hl,hv]
  have he := mul_le_mul_of_nonneg_left hn ha
  have hh : 2/x^2*k ≤ 16/x^2*a := by
    have := mul_le_mul_of_nonneg_right hl hv
    have h' := mul_le_mul_of_nonneg_left hk hv
    have h'' : 16/x^2*a = 8*(2/x^2*a) := by ring
    linarith only [this,h',h'']
  have hb : a+2/x^2 ≤ 13/16 := by linarith only [hu,hw]
  linarith only [hy,he,mul_le_mul_of_nonneg_right hh ht,
    mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le 199),pow_nonneg hp.le 199]

noncomputable def toll (d j : ℕ) := (j : ℝ) * (16 / log d ^ 2)
noncomputable def outBound (d j : ℕ) (k : ℝ) :=
  (1 + toll d j) * (8*k / L2 d ^ 10) + 16 * log d ^ 199
noncomputable def blockBound (d j : ℕ) := 1 / log d + toll d j

theorem toll_step (d j : ℕ) : toll d (j+1) = toll d j + 16/log d^2 := by
  simp [toll,add_mul]

theorem toll_le (hd : Transfer.Large K d) (hj : (j : ℝ) ≤ 10 * log d) :
    toll d j ≤ 160 / log d := by
  have hp := hd.pos
  exact (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 16/log d^2)).trans_eq (by field_simp; ring)

theorem block_small (hd : Transfer.Large K d) (hh : 11000 ≤ log d) (hj : (j : ℝ) ≤ 10 * log d) :
    blockBound d j ≤ 1/64 := by
  unfold blockBound
  apply le_trans (add_le_add le_rfl (toll_le hd hj))
  rw [← add_div,div_le_div_iff₀ hd.pos (by norm_num)]
  linarith only [hh]

theorem out_step (hd : Transfer.Large K d) (hj : (j : ℝ) ≤ 10 * log d)
    (hl : 1/4 ≤ a) (hu : a ≤ 3/4) (hk : 0 ≤ k)
    (hn : n ≤ outBound d j k) (hy : y ≤ (a+2/log d^2)*n + log d^199) :
    y ≤ outBound d (j+1) (a*k) := by
  have ht : 1 + toll d j ≤ 2 := by
    have hh : 160/log d ≤ 1 := (div_le_one hd.pos).mpr (by linarith only [hd.log])
    linarith only [toll_le hd hj,hh]
  have hp : 0 < L2 d := exp_pos _
  have he := inherit_out hd.log hl hu (show 0 ≤ 8*k / L2 d ^ 10 by positivity) ht hn hy
  rw [outBound,toll_step,← add_assoc,show 8*(a*k)/L2 d^10 = a*(8*k/L2 d^10) by ring]
  exact he

end LinearArboricity.Splitting

/-! The minimum cost and the initial degree bound are sufficient for
all copy hypotheses. We use a linear error allowance in the depth. -/

open Real

namespace LinearArboricity.Splitting
open Scale Diffusion

variable {a b k n t x y z : ℝ} {d K j : ℕ}

theorem log_huge (hw : LargeWalk d) : 11000 ≤ log d := by
  have hh := large_base hw
  have ha := add_one_le_exp (base d)
  rw [base,exp_log (zero_lt_one.trans hw.log_degree)] at ha
  unfold base at hh
  norm_num [Transfer.r0] at hh
  linarith only [hh,ha]

theorem depth_ok (hd : Transfer.Large K d) (hj : (j : ℝ) ≤ 10*log d) :
    (j : ℝ) ≤ log d ^ 2 := by
  nlinarith only [hj,hd.log]

theorem low_space (hp : Pool.Large d) (hd : Transfer.Large K d)
    (hk : L2 d ^ 2 / 2 ≤ k) (hn : k/(4*L2 d) - 8 ≤ n) :
    log d ^ 1100 ≤ n ∧ k ≤ 8*L2 d*n ∧ L2 d ≤ 16*n := by
  have hl := hp.regular.pos
  have hh := hd.log
  have hm : 512 * log d ^ 1100 ≤ L2 d := by
    refine le_trans ?_ hp.sizes.log_le
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith only [hh] : 512 ≤ log d)
      (by positivity)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hp.sizes.log_degree.le (by decide)
  have he : 128 ≤ L2 d := by
    linarith only [hm,one_le_pow₀ hp.sizes.log_degree.le (n := 1100)]
  have hx : L2 d / 8 ≤ k/(4*L2 d) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hk]
  have hw : L2 d ≤ 16*n := by linarith only [hx,hn,he]
  refine ⟨by linarith only [hw,hm,hl],?_,hw⟩
  have ha := (div_le_iff₀ (by positivity : 0 < 4*L2 d)).mp (sub_le_iff_le_add.mp hn)
  linarith only [ha,mul_le_mul_of_nonneg_right
    (by linarith only [he,hw] : 8 ≤ n) hl.le]

theorem out_space (hp : Pool.Large d) (hd : Transfer.Large K d)
    (hj : (j : ℝ) ≤ 10*log d) (hk : L2 d ^ 2 / 2 ≤ k) (hn : k/(4*L2 d) - 8 ≤ n) :
    outBound d j k ≤ n * exp (-(base d)^2/2) := by
  obtain ⟨_,hk',hn'⟩ := low_space hp hd hk hn
  have hl := hp.regular.pos
  have hx := hd.log
  have hy : 0 ≤ k := (by positivity : 0 ≤ L2 d ^ 2 / 2).trans hk
  have hm : 512 * log d ^ 199 ≤ exp (base d ^ 2/2) := by
    have hg : log d ^ 200 ≤ exp (base d ^ 2/2) := by
      rw [← log_le_iff_le_exp (pow_pos hd.pos _),log_pow]
      have h := hp.sizes.log_log
      norm_num at h ⊢
      unfold base at h ⊢
      nlinarith only [h]
    apply le_trans _ hg
    rw [show (log d)^200 = log d * log d ^ 199 from pow_succ' _ 199]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx]) (pow_nonneg hd.pos.le _)
  let q := exp (base d ^ 2/2)
  have he : q*q = L2 d := by
    unfold q L2 Scale.E
    rw [← exp_add]
    congr 1
    ring
  have hq : 0 < q := exp_pos _
  have ht : 1 + toll d j ≤ 2 := by
    have hh : 160/log d ≤ 1 := (div_le_one hd.pos).mpr (by linarith only [hd.log])
    linarith only [toll_le hd hj,hh]
  have hs : 16*log d^199*q ≤ n/2 := by
    linarith only [hn',he,mul_le_mul_of_nonneg_right hm hq.le]
  have ha : 256 * L2 d * q ≤ L2 d ^ 10 := by
    have hu : q ≤ L2 d := by
      exact exp_le_exp.mpr (by linarith only [sq_nonneg (base d)] :
        base d ^ 2 / 2 ≤ base d ^ 2)
    have hc : 256 ≤ L2 d ^ 2 := by nlinarith only [hp.regular.scale]
    apply le_trans _ (pow_le_pow_right₀ hp.regular.one (show 4 ≤ 10 by decide))
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hl.le) hq.le)
    linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hl.le 3)]
  have hb : (1 + toll d j) * (8*k/L2 d^10)*q ≤ n/2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ 8*k / L2 d ^ 10)) hq.le)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hk' hq.le,
      mul_le_mul_of_nonneg_left ha (show 0 ≤ n by linarith only [hl,hn'])]
  rw [neg_div,exp_neg,← div_eq_mul_inv]
  apply (le_div_iff₀ hq).mpr
  unfold outBound
  linarith only [hb,hs]

end LinearArboricity.Splitting
