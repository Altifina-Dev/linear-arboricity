import LinearArboricity.WaitingSidePrepare

/-! Side differences of each small expander, first for an arbitrary
child, then summed over all groups and both children. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Signs Splitting Links Scale

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} [Fintype I] {tags : J → W → V → Finset I} {large : J → Prop}
    {f z : I → Bool} {place : I → (W × V) × Bool} {w : J → ℝ} {K k d : ℕ}
    {β ε : ℝ} {j : J}

lemma sheet_sum {R : Type*} [AddCommMonoid R] (f : J × W → R) (j : J) :
    (∑ u ∈ univ.filter (fun u => u.1 = j), f u) = ∑ i, f (j,i) := by
  rw [sum_filter,Fintype.sum_prod_type,sum_comm]
  simp

lemma sheet_count (j : J) : (univ.filter (fun u : J × W => u.1 = j)).card =
    Fintype.card W := by
  simpa using sheet_sum (fun _ : J × W => (1:ℕ)) j

variable (h : Fees W (prepare tags large place f) Prod.fst w (blockSize d 47) d β ε z)
    (hd : Transfer.Large K d) (hu : Fragments.Distinct tags) (hj : ¬large j)

include h hd hu hj

lemma Fees.branch_le (hw : 0 ≤ w j) (i : W) (c : Bool) :
    (|branch (bundle tags j i) f z c|:ℝ) ≤
      |(diff (bundle tags j i) f:ℝ)| + 8*max 1 (w j/d) := by
  have he := (chosen_active tags large f (j,i) hj).spread z
  have hh := h.small hd (u := (j,i)) hw
  change (activeError (atHub (chosen_at tags large f) (j,i)) f z:ℝ) ≤ _ at hh
  rw [chosen_hub hu] at hh
  have ht : |branch (bundle tags j i) f z c| ≤ |diff (bundle tags j i) f| +
      activeError (chosen tags large f (j,i)) f z := by
    refine le_trans ?_ he
    cases c
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · exact le_add_of_nonneg_right (abs_nonneg _)
  rw [← Int.cast_abs]
  refine le_trans (Int.cast_le.mpr ht) ?_
  rw [Int.cast_add,Int.cast_abs]
  exact add_le_add le_rfl hh

lemma Fees.sum_le (hw : (d:ℝ) ≤ L2 d ^ 24 * w j)
    (hp : β ≤ 1/L2 d^100) (he : ε ≤ d/L2 d^100)
    (hk : Fintype.card W ≤ d) :
    (∑ i, ∑ c, (|branch (bundle tags j i) f z c|:ℝ)) ≤
      (∑ i, |(diff (bundle tags j i) f:ℝ)|) + 2/L2 d^20*w j := by
  have hn : (univ.filter fun u : J × W => u.1 = j).card ≤ d := (sheet_count j).trans_le hk
  have hh := h.aggregate hd hw hp he hk hn
  rw [Input.sideLoss,sheet_sum,Int.cast_sum] at hh
  simp only [prepare,chosen_hub hu] at hh
  refine le_trans ?_ (add_le_add le_rfl hh)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hu := (chosen_active tags large f (j,i) hj).spread z
  simp only [Fintype.sum_bool,← Int.cast_abs,← Int.cast_add]
  exact Int.cast_le.mpr hu

end LinearArboricity.Terminal.Project
