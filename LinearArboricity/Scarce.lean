import LinearArboricity.HighRun
import LinearArboricity.Critical

/-! The three sources of critical pairs together use at most one
position per group of the separation cost, on average. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

theorem sep_small (b : Setup V) (i : b.Time) :
    (Payment.sep b.w i.val:ℝ) ≤ log b.d :=
  (b.scales.base i.val).sep.trans ((Real.rpow_le_self_of_one_le b.scales.positive.le
    (by norm_num)).trans b.scales.degree)

theorem sparse_scale (b : Setup V) (i : b.Time) :
    let k := Splitting.target b.d
    let a := (Payment.sep b.w i.val : ℝ)
    (3/L2 b.d * k + 16 + 2 * excess b.d +
      4 * (Waiting.iota b.w / a) * k) * a ≤ k := by
  dsimp only
  have hh := b.large.regular.pos
  have hp := b.large.sizes.log_degree.le
  have hz : ((excess b.d):ℝ) ≤ L2 b.d + 1 :=
    (Nat.ceil_lt_add_one (pow_nonneg b.transfer.pos.le 75)).le.trans
      (add_le_add_right ((pow_le_pow_right₀ hp (by decide : 75 ≤ 5000)).trans
        b.large.sizes.log_le) _)
  have he : 40 * (Payment.sep b.w i.val:ℝ) ≤ L2 b.d := by
    refine le_trans (mul_le_mul_of_nonneg_left (sep_small b i) (by norm_num)) ?_
    have hw := (pow_le_pow_right₀ hp (show 2 ≤ 5000 by decide)).trans b.large.sizes.log_le
    exact le_trans (by nlinarith only [b.transfer.log] : 40*log b.d ≤ log b.d^2) hw
  have hx := (b.scales.base i.val).positive_cost
  have ht := (cycle_cost b).1
  have hc : (3/L2 b.d * Splitting.target b.d) * Payment.sep b.w i.val ≤
      (Splitting.target b.d:ℝ)/4 := by
    field_simp
    linarith only [he,hx]
  have ho : (16 + 2 * (excess b.d:ℝ)) * Payment.sep b.w i.val ≤
      (Splitting.target b.d:ℝ)/2 := by
    have hu : 16 + 2 * (excess b.d:ℝ) ≤ 5*L2 b.d := by
      linarith only [hz,b.large.regular.scale]
    linarith only [mul_le_mul_of_nonneg_right hu hx.le,
      mul_le_mul_of_nonneg_left he hh.le,(cycle_cost b).2.1]
  have hi : 4*(Waiting.iota b.w / Payment.sep b.w i.val)*Splitting.target b.d *
      Payment.sep b.w i.val ≤ (Splitting.target b.d:ℝ)/4 := by
    field_simp
    linarith only [b.scales.iota_bound]
  linarith only [hc,ho,hi]

end LinearArboricity.Channel
