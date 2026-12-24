import LinearArboricity.CutTransferFlow

/-! Variance lower bound and one-step energy contraction. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {U V : Type*} [Fintype U] [Fintype V] {W : U → V → ℝ} {γ ε : ℝ}

theorem variance_lower [Nonempty U] (f : U → ℝ) (c : ℝ) :
    normSq f - (∑ u, f u)^2 / Fintype.card U ≤ ∑ u, (f u - c)^2 := by
  have hn : (0:ℝ) < Fintype.card U := by positivity
  rw [normSq, squares_shift, sub_le_comm, le_div_iff₀ hn]
  linarith only [sq_nonneg ((∑ u, f u) - Fintype.card U * c)]

theorem Expands.energy_lower [Nonempty U] (h : Expands W (unitSide U) (unitSide V) γ)
    (a : Balanced W (unitSide U) (unitSide V) ε) (hw : ∀ u v, 0 ≤ W u v)
    (he : ε ≤ 1/2) (hg : 0 ≤ γ) (f : U → ℝ) (g : V → ℝ) :
    γ^2/3 * (normSq f - (∑ u, f u)^2 / Fintype.card U) ≤
      energy tail head (Function.uncurry W) (Sum.elim f g) := by
  obtain ⟨c, hc⟩ := h.small_cuts.centered (fun e ↦ hw e.1 e.2) (a.upper he) hg (Sum.elim f g)
  rw [Fintype.sum_sum_type] at hc
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hc
  exact (variance_lower f c).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem Expands.flow_step [Nonempty U] (h : Expands W (unitSide U) (unitSide V) γ)
    (a : Balanced W (unitSide U) (unitSide V) ε) (hw : ∀ u v, 0 ≤ W u v)
    (he : ε ≤ 1/2) (hg : 0 ≤ γ) (f : U → ℝ) :
    (1-ε) * normSq (flow W f) ≤ (1+ε-γ^2/3)*normSq f +
      γ^2/3 * ((∑ u, f u)^2/Fintype.card U) := by
  linarith only [(h.energy_lower a hw he hg f (flow W f)).trans (a.energy_upper f)]

theorem Expands.cheeger (h : Expands W (unitSide U) (unitSide V) γ)
    (a : Balanced W (unitSide U) (unitSide V) ε) (hw : ∀ u v, 0 ≤ W u v)
    (he : ε ≤ 1/2) (hg : 0 ≤ γ) (f : U → ℝ) (g : V → ℝ)
    (hz : (∑ u, f u) + (∑ v, g v) = 0) :
    γ^2/3 * (normSq f + normSq g) ≤
      ∑ u, ∑ v, W u v * (f u - g v)^2 := by
  have hsum : ∑ z : U ⊕ V, Sum.elim f g z = 0 := by
    rw [Fintype.sum_sum_type]
    exact hz
  have hc := h.small_cuts.cheeger (fun e ↦ hw e.1 e.2) (a.upper he) hg hsum
  simpa only [normSq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, energy,
    Fintype.sum_prod_type, Function.uncurry, tail, head] using hc

end LinearArboricity.Cut
