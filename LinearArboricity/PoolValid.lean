import LinearArboricity.PoolTimes
import LinearArboricity.PoolScale

/-! Scheduling sizes satisfy the numeric hypotheses of the pool sampling. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Pool
open Body Scale Stage

variable {d q r : ℕ} {ks : List ℕ}

lemma Large.small (h : Large d) :
    24 * L4 d ^ 10 * (d : ℝ) ^ (0.01 : ℝ) ≤ (d : ℝ) - 1 := by
  have ht : 2304 ≤ L4 d ^ 12 := le_trans (by norm_num : (2304 : ℝ) ≤ 2 ^ 12)
    (pow_le_pow_left₀ (by norm_num) h.four 12)
  have he : L4 d ^ 12 * L4 d ^ 20 ≤ d := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ h.one (show 12 + 20 ≤ 300 by decide)).trans h.costs.four_le
  have hu : (48 * L4 d ^ 10)^2 ≤ d := by
    linarith only [he, mul_le_mul_of_nonneg_right ht (pow_nonneg h.pos.le 20)]
  have hs : ((d : ℝ) ^ (0.01 : ℝ)) ^ 2 ≤ d := by
    rw [← Real.rpow_mul_natCast h.regular.dpos.le]
    exact (Real.rpow_le_rpow_of_exponent_le h.regular.degree.le
      (show (0.01 : ℝ) * (2 : ℕ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d from
    (by exact_mod_cast h.regular.degree : 1 < d))
  linarith only [hu, hs, hd, sq_nonneg (48 * L4 d ^ 10 - (d : ℝ) ^ (0.01 : ℝ))]

lemma Large.count (h : Large d) (hs : Schedule (Stage.minimum d) q ks r)
    (he : d = 2 * q + 1) : Fintype.card (Fin ks.length) ≤ n0 d := by
  have hm := (minimum_power d).pos
  have hr := hs.remainder.1
  have hh := hs.sum
  have hq : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hl := (Real.log_le_log hq (show (q : ℝ) ≤ d by exact_mod_cast
    (show q ≤ d by omega))).trans h.log
  have hc : (4 : ℝ) * L2 d ≤ Real.log (n0 d) := by
    refine le_trans ?_ ((pow_le_pow_right₀ h.regular.one
      (show 2 ≤ 2000 by decide)).trans h.log_n)
    nlinarith only [h.regular.scale]
  have hn : (0 : ℝ) < n0 d := by linarith [h.bounds.large]
  rw [Fintype.card_fin]
  exact_mod_cast (show (ks.length : ℝ) ≤ n0 d by
    linarith only [hs.length, hl, hc, Real.log_le_sub_one_of_pos hn])

noncomputable def probabilities (d : ℕ) {I : Type*} [Fintype I] (t : I → ℝ) :
    Option I → ℝ
  | none => 1 - ∑ i, t i / ((d : ℝ) - 1)
  | some i => t i / ((d : ℝ) - 1)

lemma Large.valid (h : Large d) (hs : Schedule (Stage.minimum d) q ks r)
    (he : d = 2 * q + 1) (last : Fin ks.length) (hlast : last.val + 1 = ks.length) :
    Valid d (probabilities d (time (Scale.tau d) r ks)) (time (Scale.tau d) r ks) last := by
  let t := time (Scale.tau d) r ks
  have ht (i : Fin ks.length) : L4 d ^ 10 ≤ t i := by
    have hh := (target_bounds (schedule_drop hs i.val) (drop_nonempty i) h.tau.1 h.tau.2).1
    exact (minimum_bound d).trans (by
      change (_ : ℝ) ≤ target (Scale.tau d) r (ks.drop i.val)
      linarith only [hh, Nat.cast_nonneg (α := ℝ) (Stage.minimum d)])
  have hpos i : 0 ≤ t i := (pow_nonneg h.pos.le _).trans (ht i)
  have hp := h.regular.denom
  have hh : ∑ i, t i / ((d : ℝ) - 1) ≤ 1 := by
    rw [← Body.sum_div, div_le_iff₀ hp, one_mul]
    have he' : (d : ℝ) = 2 * q + 1 := by exact_mod_cast he
    exact (time_sum hs h.tau.2).trans (by linarith only [he'])
  refine ⟨⟨?_, ?_⟩, h.bounds, h.count hs he, fun _ => rfl, fun i => h.tail.trans (ht i), ?_, ?_⟩
  · rintro (_ | i)
    · exact sub_nonneg.mpr hh
    · exact div_nonneg (hpos i) hp.le
  · rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  · intro i
    change 1024 * Real.log (n0 d) ≤ t i / ((d : ℝ) - 1) * (d / L2 d ^ 2100)
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hp (pow_pos h.regular.pos _))]
    have hc := mul_le_mul_of_nonneg_right (h.cut.trans (ht i)) hp.le
    linarith only [hc, hpos i]
  · change t last / ((d : ℝ) - 1) * (d : ℝ) ^ (0.01 : ℝ) ≤ 1
    rw [div_mul_eq_mul_div, div_le_iff₀ hp, one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h.small
    have hx : t last ≤ 12 * Stage.minimum d := last_bound hs _ h.tau.2 last hlast
    linarith only [hx, minimum_lt h.costs]

end LinearArboricity.Pool
