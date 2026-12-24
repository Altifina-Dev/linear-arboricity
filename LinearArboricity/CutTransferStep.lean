import LinearArboricity.CutTransferVariance

/-! Quantitative contraction on one normalized layer of the directed graph. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U V : Type*} [Fintype U] [Fintype V] {W : U → V → ℝ}
    {γ ε a : ℝ} {f : U → ℝ}

/-- Comparison for the normalized second moment. The term z measures excess
over the target 1 + 8a. -/
theorem step_bound {x y m z : ℝ} (hz : 0 ≤ z) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hs : 2*ε ≤ γ^2/12)
    (ht : 2*ε*(1+8*a) ≤ γ^2/3*a)
    (hm : m^2 ≤ 1+7*a) (hx : x ≤ 1+8*a+z)
    (h : (1-ε)*y ≤ (1+ε-γ^2/3)*x + γ^2/3*m^2) :
    y ≤ 1+8*a + z*exp (-(γ^2/4)) := by
  have hp : 0 ≤ 1+ε-γ^2/3 := by nlinarith only [he, hg, hg']
  have hb : 1+ε-γ^2/3 ≤ (1-ε) * exp (-(γ^2/4)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (by linarith only [he'] : 0 ≤ 1-ε))
    linarith only [hs, mul_nonneg he (sq_nonneg γ)]
  apply le_of_mul_le_mul_left _ (by linarith only [he'] : 0 < 1-ε)
  linarith only [h, ht, mul_le_mul_of_nonneg_left hx hp,
    mul_le_mul_of_nonneg_left hm (sq_nonneg γ), mul_le_mul_of_nonneg_right hb hz]

theorem normSq_le (hf : ∀ u, 0 ≤ f u) : normSq f ≤ (∑ u, f u)^2 := by
  rw [sq, sum_mul]
  exact sum_le_sum fun u _ ↦ by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := f) (fun u _ ↦ hf u)
      (mem_univ _)) (hf _)

theorem Expands.moment [Nonempty U] (h : Expands W (unitSide U) (unitSide V) γ)
    (b : Balanced W (unitSide U) (unitSide V) ε) (hw : ∀ u v, 0 ≤ W u v)
    (he : ε ≤ 1/2) (hg : 0 ≤ γ) (hn : Fintype.card U = Fintype.card V) (f : U → ℝ) :
    (1-ε) * (Fintype.card V * normSq (flow W f)) ≤
      (1+ε-γ^2/3)*(Fintype.card U * normSq f) + γ^2/3*(∑ u, f u)^2 := by
  have hp : (0:ℝ) < Fintype.card U := by positivity
  have hh := mul_le_mul_of_nonneg_left (h.flow_step b hw he hg f) hp.le
  rw [mul_add, mul_left_comm (Fintype.card U : ℝ) (γ^2/3), mul_div_cancel₀ _ hp.ne'] at hh
  rw [← hn]
  linarith only [hh]

omit [Fintype V] in
theorem flow_nonneg (hw : ∀ u v, 0 ≤ W u v) (hf : ∀ u, 0 ≤ f u) (v : V) :
    0 ≤ flow W f v := sum_nonneg fun u _ ↦ mul_nonneg (hw u v) (hf u)

end LinearArboricity.Cut
