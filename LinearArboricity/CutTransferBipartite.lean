import LinearArboricity.CutTransferCoarea
import LinearArboricity.CutTransferLayer

/-! The two-sided cut convention gives the small-set inequality on the disjoint union. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {U V : Type*} [Fintype U] [Fintype V] {W : U → V → ℝ} {γ : ℝ}

def tail (e : U × V) : U ⊕ V := Sum.inl e.1
def head (e : U × V) : U ⊕ V := Sum.inr e.2

noncomputable def leftSet (T : Finset (U ⊕ V)) := univ.filter fun u ↦ Sum.inl u ∈ T
noncomputable def rightSet (T : Finset (U ⊕ V)) := univ.filter fun v ↦ Sum.inr v ∈ T

theorem parts_total (T : Finset (U ⊕ V)) :
    total (unitSide U) (leftSet T) + total (unitSide V) (rightSet T) = T.card := by
  have he : (∑ z, if z ∈ T then (1:ℝ) else 0) = T.card := by
    rw [← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul, mul_one]
  rw [← he, Fintype.sum_sum_type]
  simp only [total, unitSide, leftSet, rightSet, ← sum_filter]

theorem rect_product (W : U → V → ℝ) (T : Finset U) (S : Finset V) :
    rect W (unitSide U) (unitSide V) T S =
      ∑ e : U × V, if e.1 ∈ T ∧ e.2 ∈ S then W e.1 e.2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [rect, unitSide, level, id_eq, mul_one, one_mul]
  calc
    _ = ∑ u, if u ∈ T then ∑ v ∈ S, W u v else 0 := by
      rw [← sum_filter, filter_univ_mem]
    _ = _ := by
      refine sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ T
      · simp only [hu, if_true, true_and, ← sum_filter, filter_univ_mem]
      · simp [hu]

theorem crossing_variation (W : U → V → ℝ) (T : Finset (U ⊕ V)) :
    crossing W (unitSide U) (unitSide V) (leftSet T) (rightSet T) =
      variation tail head (Function.uncurry W) (flag T) := by
  rw [crossing, rect_product, rect_product, ← sum_add_distrib, variation]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases hu : Sum.inl e.1 ∈ T <;> by_cases hv : Sum.inr e.2 ∈ T <;>
    simp [leftSet, rightSet, flag, tail, head, hu, hv, Function.uncurry]

theorem Expands.small_cuts (h : Expands W (unitSide U) (unitSide V) γ) :
    SmallCuts tail head (Function.uncurry W) γ := by
  intro T ht
  have he := h (leftSet T) (rightSet T)
  have hl : (leftSet T)ᶜ = leftSet Tᶜ := by ext; simp [leftSet]
  have hr : (rightSet T)ᶜ = rightSet Tᶜ := by ext; simp [rightSet]
  have hh : (T.card : ℝ) ≤ Tᶜ.card := by
    apply Nat.cast_le.mpr
    convert ht using 1
    congr!
  rw [hl, hr, parts_total, parts_total, min_eq_left hh,
    crossing_variation] at he
  exact he

end LinearArboricity.Cut
