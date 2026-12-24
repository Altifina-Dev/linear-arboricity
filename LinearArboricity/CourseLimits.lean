import LinearArboricity.Course

/-! Scale comparisons for the simultaneous levels. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

theorem stages_depth (he : 2^r*k = b.ks.get i) (hk : 0 < k) :
    k ≤ b.d ∧ (r:ℝ) ≤ 2*log b.d ∧ ((i.val+1+r:ℕ):ℝ) ≤ 10*log b.d ∧
      (r:ℝ) ≤ L2 b.d^2 := by
  have hc : 2^r*k ≤ b.d := he.le.trans (b.stages i)
  have hh : (2:ℝ)^r ≤ b.d := by
    exact_mod_cast (Nat.le_mul_of_pos_right _ hk).trans hc
  have he' := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at he'
  have ht : 1/2 ≤ log (2:ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at this
    linarith
  have hr : (r:ℝ) ≤ 2*log b.d := by
    linarith only [he',mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) r)]
  have hi : ((i.val+1:ℕ):ℝ) ≤ 4*log b.d :=
    (Nat.cast_le.mpr i.isLt).trans b.length
  have hl := b.transfer.log
  have hj : (r:ℝ) ≤ 10*log b.d := by linarith only [hr,hl]
  refine ⟨(Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)).trans hc,hr,?_,?_⟩
  · rw [Nat.cast_add]
    linarith only [hi,hr,hl]
  · exact (depth_ok b.transfer hj).trans ((pow_le_pow_right₀ b.large.sizes.log_degree.le
      (show 2 ≤ 5000 by decide)).trans (b.large.sizes.log_le.trans
      (le_self_pow₀ b.large.regular.one (by decide))))

theorem stages_toll (hj : (y:ℝ) ≤ 10*log b.d) (i : b.Time) :
    Splitting.toll b.d y ≤ Waiting.iota b.w / (Payment.sep b.w i.val) ∧
    4*Waiting.iota b.w + Splitting.toll b.d y ≤ 1/64 := by
  have hh := b.scales.transfer (A := 160)
    (by linarith only [b.scales.log_bound,b.low]) i.val
  have hm := (b.scales.base i.val).cost
  have ht := (toll_le b.transfer hj).trans (hh.trans
    (div_le_div_of_nonneg_left b.scales.iota_pos.le (zero_lt_one.trans_le hm)
      (by linarith only [hm])))
  exact ⟨ht,by linarith only [ht.trans (div_le_self b.scales.iota_pos.le hm),
    b.scales.iota_bound]⟩

theorem cycle_cost (b : Setup V) :
    0 < (Splitting.target b.d : ℝ) ∧
    L2 b.d^2/2 ≤ (Splitting.target b.d : ℝ) ∧
    log b.d^2 ≤ (Splitting.target b.d : ℝ) := by
  have ht := target_size b.d
  have hh := (pow_le_pow_right₀ b.large.sizes.log_degree.le (show 2 ≤ 5000 by decide)).trans
    b.large.sizes.log_le
  have hz := mul_le_mul_of_nonneg_right (b.large.regular.scale) (b.large.regular.pos.le)
  exact ⟨by exact_mod_cast ht.1.pos,by linarith only [ht.2.2],
    by nlinarith only [hz,hh,ht.2.2,b.large.regular.pos]⟩

end LinearArboricity.Channel
