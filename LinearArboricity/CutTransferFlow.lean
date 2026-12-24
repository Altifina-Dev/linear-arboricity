import LinearArboricity.CutTransferBipartite
import LinearArboricity.CutTransferEnergy

/-! Energy and movement of mass through a single normalized bipartite layer. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {U V : Type*} [Fintype U] [Fintype V] {W : U → V → ℝ} {γ ε : ℝ}

noncomputable def normSq (f : U → ℝ) := ∑ u, f u ^ 2

noncomputable def flow (W : U → V → ℝ) (f : U → ℝ) (v : V) := ∑ u, W u v * f u

omit [Fintype U] in
theorem Close.row (a : Close W (unitSide U) (unitSide V) ε) (u : U) :
    1-ε ≤ ∑ v, W u v ∧ ∑ v, W u v ≤ 1+ε := by
  simpa only [level, unitSide, id_eq, mul_one] using a u

theorem Balanced.diagonal (a : Balanced W (unitSide U) (unitSide V) ε) (f : U ⊕ V → ℝ) :
    ∑ e : U × V, W e.1 e.2 * (f (tail e)^2 + f (head e)^2) ≤ (1+ε) * normSq f := by
  simp only [normSq, Fintype.sum_sum_type, Fintype.sum_prod_type, tail, head, mul_add,
    sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun u _ ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (a.left.row u).2 (sq_nonneg _)
  · rw [sum_comm, mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (a.right.row v).2 (sq_nonneg _)

theorem Balanced.upper (a : Balanced W (unitSide U) (unitSide V) ε) (he : ε ≤ 1/2) :
    UpperDegrees tail head (Function.uncurry W) := by
  intro f
  exact (a.diagonal f).trans (mul_le_mul_of_nonneg_right (by linarith only [he])
    (sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem Balanced.flow_sum (a : Balanced W (unitSide U) (unitSide V) ε) {f : U → ℝ}
    (hf : ∀ u, 0 ≤ f u) :
    (1-ε) * ∑ u, f u ≤ ∑ v, flow W f v ∧ ∑ v, flow W f v ≤ (1+ε) * ∑ u, f u := by
  unfold flow
  rw [sum_comm, mul_sum, mul_sum]
  simp only [← sum_mul]
  exact ⟨sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (a.left.row u).1 (hf u),
    sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (a.left.row u).2 (hf u)⟩

theorem energy_step (W : U → V → ℝ) (f : U → ℝ) (g : V → ℝ) :
    energy tail head (Function.uncurry W) (Sum.elim f g) =
      (∑ e : U × V, W e.1 e.2 * (f e.1 ^ 2 + g e.2 ^ 2)) -
      2 * ∑ v, flow W f v * g v := by
  have he : (∑ v, flow W f v * g v) = ∑ e : U × V, W e.1 e.2 * f e.1 * g e.2 := by
    simp only [flow, sum_mul, Fintype.sum_prod_type]
    exact sum_comm
  rw [energy, he, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [tail, head, Function.uncurry, Sum.elim_inl, Sum.elim_inr]
  ring

theorem Balanced.energy_upper (a : Balanced W (unitSide U) (unitSide V) ε) (f : U → ℝ) :
    energy tail head (Function.uncurry W) (Sum.elim f (flow W f)) ≤
      (1+ε) * normSq f - (1-ε) * normSq (flow W f) := by
  have he := a.diagonal (Sum.elim f (flow W f))
  simp only [tail, head, Sum.elim_inl, Sum.elim_inr, normSq, Fintype.sum_sum_type] at he
  rw [energy_step]
  simp only [normSq, ← sq]
  linarith only [he]

end LinearArboricity.Cut
