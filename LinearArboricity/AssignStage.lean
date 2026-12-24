import LinearArboricity.Assign
import LinearArboricity.SpreadPower
import LinearArboricity.WaitingTransferRound

/-! The numerical allowance for exact fractional assignments. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {F H : SimpleGraph V} {h z d u : V → ℝ}
    {α : ℝ} {m n : ℕ}

open Real Scale

variable {K D : ℕ}

theorem allowance (g : Transfer.Large K D) :
    (time D : ℝ) * (1/log D^4) +
    ((time D + 1 : ℕ) : ℝ) * (1/Transfer.scale D^4) /
      (1-(1-1/Transfer.scale D^3)) ≤ 1/8 := by
  have hp := g.pos
  have ht := Nat.floor_le (show 0 ≤ log D / base D by
    exact div_nonneg hp.le (by linarith only [g.growth.base_one]))
  have h : (time D : ℝ) ≤ log D :=
    ht.trans (div_le_self hp.le g.growth.base_one)
  have he := Transfer.Large.d_le g
  have hd := g.two
  have hs : 0 < Transfer.scale D := by linarith only [hd,he]
  have hl := g.log
  have hu := g.cover.size
  have h1 : (time D : ℝ) * (1/log D^4) ≤ 1/16 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hh := pow_le_pow_right₀ (show 1 ≤ log D by linarith only [hl]) (show 2 ≤ 4 by decide)
    nlinarith only [h,hl,hh]
  refine le_trans (add_le_add h1 (show _ ≤ 1/16 from ?_)) (by norm_num)
  rw [sub_sub_cancel,Nat.cast_add,Nat.cast_one]
  field_simp
  have hh := pow_le_pow_right₀ (show 1 ≤ log D by linarith only [hl]) (show 2 ≤ 6 by decide)
  nlinarith only [h,hl,hh,hu,he]

theorem Flexible.assign_stage (g : Transfer.Large K D) (c : Flexible F h)
    (hl : 1/4 ≤ α) (hu : α ≤ 3/4)
    (h0 : ∀ x, |normalized d h u α x| ≤ 1/log D^4)
    (hf : ∀ x, |act (steps (walk F h) (time D)) (normalized d h u α) x| ≤
      1/Transfer.scale D^4)
    (hr : ∀ x, ∑ y, steps (walk F h) (time D+1) x y ≤ 1-1/Transfer.scale D^3) :
    ∃ z, Correct F d h u α z := by
  have hh := g.one.trans g.d_le
  have hp := zero_lt_one.trans_le hh
  have hl' : 0 ≤ 1 - 1/Transfer.scale D^3 := by
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ hh))
  exact c.assign hl hu (by positivity) (by positivity) hl'
    (sub_lt_self _ (by positivity)) h0 hf hr (allowance g)

end LinearArboricity.Diffusion
