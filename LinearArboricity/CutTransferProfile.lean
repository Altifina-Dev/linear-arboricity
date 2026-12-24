import LinearArboricity.CutTransferMixScale
import LinearArboricity.CutTransferStep

/-! Movement of mass from one fixed endpoint through the intermediate layers. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U V : Type*} [Fintype U] [Fintype V] {W : U → V → ℝ}
    {ζ : ℝ} {k : ℕ} {f : U → ℝ}

structure Profile (ζ : ℝ) (k : ℕ) (f : U → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ f u
  mass : |(∑ u, f u) - 1| ≤ (k+1:ℝ) * (5/2 * (1/ζ^4))
  moment : Fintype.card U * normSq f ≤ 1 + 8*(1/ζ) +
    4*Fintype.card U*exp (-(k*(rate ζ)^2/4))

theorem Profile.start (h : Mixing ζ) (hf : ∀ u, 0 ≤ f u)
    (hs : |(∑ u, f u) - 1| ≤ 2*(1/ζ^4)) : Profile ζ 0 f := by
  have hp := h.pos
  have hh : (∑ u, f u) ≤ 2 := by linarith only [(abs_le.mp hs).2, h.errors.1]
  have hx : normSq f ≤ 4 := (normSq_le hf).trans
    ((pow_le_pow_left₀ (sum_nonneg fun u _ ↦ hf u) hh 2).trans_eq (by norm_num))
  refine ⟨hf, ?_, ?_⟩
  · rw [Nat.cast_zero]
    linarith only [hs, show 0 < 1/ζ^4 by positivity]
  · simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, exp_zero]
    linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (Fintype.card U)),
      h.inv.1]

theorem Profile.range (p : Profile ζ k f) (h : Mixing ζ) (hk : k+1 ≤ ⌈ζ^3⌉₊) :
    |(∑ u, f u) - 1| ≤ 3*(1/ζ) := p.mass.trans (h.short hk)

theorem Profile.square (p : Profile ζ k f) (h : Mixing ζ) (hk : k+1 ≤ ⌈ζ^3⌉₊) :
    (∑ u, f u)^2 ≤ 1 + 7*(1/ζ) := by
  have hh := (abs_le.mp (p.range h hk)).2
  have hb : (∑ u, f u) ≤ 1 + 3*(1/ζ) := by linarith only [hh]
  refine le_trans (pow_le_pow_left₀ (sum_nonneg fun u _ ↦ p.nonneg u) hb 2) ?_
  nlinarith only [h.inv.1, h.inv.2]

theorem Profile.step [Nonempty U] (p : Profile ζ k f) (h : Mixing ζ) (hk : k+1 ≤ ⌈ζ^3⌉₊)
    (hn : Fintype.card U = Fintype.card V)
    (hw : ∀ u v, 0 ≤ W u v) (a : Balanced W (unitSide U) (unitSide V) (2*(1/ζ^4)))
    (e : Expands W (unitSide U) (unitSide V) (rate ζ)) :
    Profile ζ (k+1) (flow W f) := by
  have hp := h.pos
  have he : 0 ≤ 1/ζ^4 := by positivity
  have hx : (∑ u, f u) ≤ 5/4 := by
    linarith only [(abs_le.mp (p.range h hk)).2, h.inv.2]
  refine ⟨flow_nonneg hw p.nonneg, ?_, ?_⟩
  · obtain ⟨hl, hr⟩ := a.flow_sum p.nonneg
    rw [abs_le, Nat.cast_add, Nat.cast_one]
    obtain ⟨h₁, h₂⟩ := abs_le.mp p.mass
    constructor <;> linarith only [hl, hr, h₁, h₂, mul_le_mul_of_nonneg_left hx he]
  · obtain ⟨he₁, he₂, he₃⟩ := h.errors
    have hh := step_bound (by positivity) (mul_nonneg (by norm_num) he) he₁
      h.ratio.1.le h.ratio.2 he₂ he₃ (p.square h hk) p.moment (e.moment a hw he₁ h.ratio.1.le hn f)
    rw [mul_assoc (4*(Fintype.card U : ℝ)), ← exp_add, hn] at hh
    rw [Nat.cast_add, Nat.cast_one, show -(((k:ℝ)+1)*(rate ζ)^2/4) =
      -(k*(rate ζ)^2/4) + -((rate ζ)^2/4) by ring]
    exact hh

theorem Profile.middle (p : Profile ζ k f) (h : Mixing ζ) (hk : ζ^3/6 - 2 ≤ k)
    (hn : (Fintype.card U : ℝ) ≤ exp ζ) :
    Fintype.card U * normSq f ≤ 1 + 9*(1/ζ) := by
  linarith only [p.moment, h.long hk hn]

end LinearArboricity.Cut
