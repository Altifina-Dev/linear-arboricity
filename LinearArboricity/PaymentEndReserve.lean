import LinearArboricity.PaymentEndParameters
import LinearArboricity.WaitingReserveOutcome

/-! Scale comparisons for the groups at which positions are
reserved for the exits. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Endgame

open Scale Waiting Terminal.Project

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {c : ℕ}

theorem Parameters.reserve (p : Parameters b) (hl : log b.w / 2 ≤ c) (hu : (c:ℝ) ≤ 2*log b.w) :
    ReserveScale c b.d (Body.eta b.ρ b.θ) := by
  have hp := b.scales.logpos
  have h₀ : 1000 ≤ log b.w ^ ((1:ℝ)/4) := by linarith only [b.scales.threshold,b.low]
  have h₁ : 1000 ≤ iota b.w * log b.w := by
    refine h₀.trans ?_
    calc
      _ ≤ log b.w ^ (-(1:ℝ)/4+1) :=
        Real.rpow_le_rpow_of_exponent_le b.scales.one (by norm_num)
      _ = _ := by rw [Real.rpow_add hp,Real.rpow_one,iota]
  have h₂ : 1000 ≤ log b.w :=
    h₀.trans (Real.rpow_le_self_of_one_le b.scales.one (by norm_num))
  have h₃ : 8000 ≤ Body.eta b.ρ b.θ * log b.w := by
    linarith only [h₁,mul_le_mul_of_nonneg_right p.escape hp.le]
  have hw := zero_lt_one.trans b.scales.positive
  have h₄ : log b.w ≤ L2 b.d := by
    refine le_trans ?_ (b.scales.degree.trans b.large.log)
    linarith only [Real.log_le_sub_one_of_pos hw]
  have he := b.prepared.eta_pos
  refine ⟨?_,?_,le_trans (by norm_num) (h₃.trans (mul_le_mul_of_nonneg_left h₄ he.le)),?_⟩
  · exact_mod_cast (show (36:ℝ) ≤ c by linarith only [h₂,hl])
  · linarith only [h₃,mul_le_mul_of_nonneg_left hl he.le]
  · have hh : b.w^4 ≤ L2 b.d :=
      (pow_le_pow_left₀ hw.le b.scales.degree 4).trans
        ((pow_le_pow_right₀ b.large.sizes.log_degree.le (by decide : 4 ≤ 5000)).trans
          b.large.sizes.log_le)
    refine le_trans ?_ hh
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    have hz : log (2:ℝ) ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hu,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) c)]

end LinearArboricity.Payment.Endgame
