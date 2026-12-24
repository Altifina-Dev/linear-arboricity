import LinearArboricity.CutTransferPorts
import LinearArboricity.CutTransferOutside

/-! Scale comparisons for assigning the pool and applying the directed Hamilton lemma. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.Assign

open Body Scale

variable {d : ℕ}

noncomputable def tol (d : ℕ) := 1 / L2 d ^ 40000 / 3

noncomputable def rate (d : ℕ) := 1 / L2 d ^ 2100 / 200 * L3 d ^ 2

structure ScaleBounds (d : ℕ) : Prop where
  positive : 0 < tol d
  half : tol d ≤ 1/2
  close : 2 / L3 d ^ 18 ≤ tol d
  mix : Mixing (L2 d^10000)
  degree : (L2 d^10000)^6000 ≤ L3 d^2
  error : 3 * tol d ≤ 1 / (L2 d^10000)^4
  ratio : target (L2 d^10000) * L3 d^2 ≤ (1-tol d) * rate d
  risk : L3 d ≤ (tol d)^2 / 16 * rate d

theorem assignment_scale (g : Growth 60000000 d) (hd : Ready d) : ScaleBounds d := by
  have hp := hd.pos
  have ha : 2 ≤ L3 d := (g.one 3).trans (Nat.le_ceil _)
  have ho : 1 ≤ L3 d := by linarith only [ha]
  have hb := zero_lt_one.trans_le ho
  have he (k : ℕ) (hk : k ≤ 60000000) : L2 d^k ≤ L3 d :=
    (pow_le_pow_right₀ hd.one hk).trans g.two_le
  have hh : tol d ≤ 1/2 := by
    unfold tol
    linarith only [one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hd.one (n := 40000))]
  refine ⟨by unfold tol; positivity,hh,?_,⟨?_⟩,?_,?_,?_,?_⟩
  · have hh' : 6*L2 d^40000 ≤ L3 d^18 := by
      refine le_trans (mul_le_mul_of_nonneg_right (by linarith only [hd.scale] : 6 ≤ L2 d)
        (pow_nonneg hp.le _)) ?_
      rw [← pow_succ']
      exact (he _ (by decide)).trans (le_self_pow₀ ho (by decide))
    rw [tol,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hh']
  · refine le_trans ?_ (pow_le_pow_right₀ hd.one (by decide : 5 ≤ 10000))
    exact (by norm_num : (1000000:ℝ) ≤ 16^5).trans (pow_le_pow_left₀ (by norm_num) hd.scale _)
  · rw [← pow_mul]
    exact (he _ (by decide)).trans (le_self_pow₀ ho (by decide))
  · rw [tol,← pow_mul,show 10000 * 4 = (40000 : ℕ) from rfl]
    linarith
  · have ht : target (L2 d^10000) ≤ 1/L2 d^2103 := by
      rw [target, ← Real.rpow_natCast_mul hp.le, one_div, ← Real.rpow_natCast,
        ← Real.rpow_neg hp.le]
      exact Real.rpow_le_rpow_of_exponent_le hd.one (by norm_num)
    have hc : 400 * L2 d^2100 ≤ L2 d^2103 := by
      have hu : 400 ≤ L2 d^3 :=
        (by norm_num : (400:ℝ) ≤ 16^3).trans (pow_le_pow_left₀ (by norm_num) hd.scale _)
      refine le_trans (mul_le_mul_of_nonneg_right hu (pow_nonneg hp.le _)) ?_
      rw [← pow_add]
    rw [rate, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (ht.trans ?_) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (by linarith only [hh] : 1/2 ≤ 1-tol d) (by positivity))
    rw [div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hc]
  · have hh' : 28800 * L2 d^82100 ≤ L3 d := by
      have hu : 28800 ≤ L2 d^4 :=
        (by norm_num : (28800:ℝ) ≤ 16^4).trans (pow_le_pow_left₀ (by norm_num) hd.scale _)
      refine le_trans (mul_le_mul_of_nonneg_right hu (pow_nonneg hp.le _)) ?_
      rw [← pow_add]
      exact he _ (by decide)
    unfold rate tol
    field_simp
    linarith only [hh']

theorem scale_order (hd : Ready d) {m : ℕ} (hm : 0 < m) (hu : m ≤ 2*n0 d) :
    log m ≤ L2 d^10000 := by
  have hp := hd.pos
  have hn : (0:ℝ) < n0 d := (exp_pos _).trans_le (Nat.le_ceil _)
  have he : (m:ℝ) ≤ 2*n0 d := by exact_mod_cast hu
  refine le_trans (log_le_log (by positivity) he) ?_
  rw [log_mul (by norm_num) hn.ne']
  refine le_trans ?_ (pow_le_pow_right₀ hd.one (by decide : 2002 ≤ 10000))
  rw [show (2002:ℕ) = 2001+1 from rfl, pow_succ]
  linarith only [hd.size, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    one_le_pow₀ hd.one (n := 2001),mul_le_mul_of_nonneg_left hd.scale (pow_nonneg hp.le 2001)]

theorem scale_cost (g : Growth 60000000 d) (hd : Ready d)
    {I : Type*} [Fintype I] (m : I → ℕ) (hm : ∀ i, m i ≤ 2*n0 d)
    (hi : Fintype.card I ≤ 2*d) :
    ∑ i, 8*(m i:ℝ)*exp (-L3 d) < 1 := by
  have hp := hd.pos
  have hn : (0:ℝ) < n0 d := (exp_pos _).trans_le (Nat.le_ceil _)
  have he : ∑ i, 8*(m i:ℝ)*exp (-L3 d) ≤ 32*d*n0 d*exp (-L3 d) := by
    refine le_trans (sum_le_sum (s := univ) (fun i _ ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show (m i:ℝ) ≤ 2*n0 d by exact_mod_cast hm i)
        (by norm_num : (0:ℝ) ≤ 8)) (exp_pos (-L3 d)).le)) ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (show (Fintype.card I:ℝ) ≤ 2*d by exact_mod_cast hi) (by positivity)) ?_
    exact le_of_eq (by ring)
  have hl : log d ≤ L2 d :=
    (le_self_pow₀ g.log_degree.le (by decide : 60000000 ≠ 0)).trans g.log_le
  have hh : log 32 + log d + log (n0 d) < L3 d := by
    refine lt_of_lt_of_le ?_ ((pow_le_pow_right₀ hd.one
      (by decide : 2002 ≤ 60000000)).trans g.two_le)
    rw [show (2002:ℕ) = 2001+1 from rfl,pow_succ]
    linarith only [hd.size,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32),
      le_self_pow₀ hd.one (by decide : 2001 ≠ 0),hd.scale,
      mul_le_mul_of_nonneg_left hd.scale (pow_nonneg hp.le 2001)]
  have hd' := hd.dpos
  refine he.trans_lt ?_
  rw [exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _), ← Real.log_lt_iff_lt_exp (by positivity),
    log_mul (by positivity) hn.ne',log_mul (by norm_num) hd'.ne']
  exact hh

end LinearArboricity.Cut.Assign
