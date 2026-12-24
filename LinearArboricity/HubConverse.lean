import LinearArboricity.PaymentTrace
import LinearArboricity.ParitySide

/-! For accounting it suffices to prove three inequalities at a
split. This permits padding a hub of odd size with one extra end. -/

open Finset
open scoped Classical

namespace LinearArboricity.Payment

variable {a b z m D : ℝ}

theorem HubSplit.of_spread (ha : 0 ≤ a) (hm : 0 ≤ m+D)
    (hb : b ≤ a+(m+D)) (hz : z ≤ a+(m+D)) (hs : b+z ≤ a+2*(m+D)) :
    HubSplit a b z m D := by
  let l := max (b-(m+D)) 0
  let r := max (z-(m+D)) 0
  have hh : l+r ≤ a := by
    unfold l r
    rcases max_choice (b-(m+D)) 0 with h|h <;>
      rcases max_choice (z-(m+D)) 0 with h'|h' <;> rw [h,h'] <;> linarith
  have hl : 0 ≤ l := le_max_right _ _
  have hr : 0 ≤ r := le_max_right _ _
  refine ⟨fun i => if i then l else 0,fun i => if i then 0 else r,
    fun i => if i then m+D else 0,?_,?_,?_,?_,?_⟩
  · intro i
    cases i <;> simp
  · simpa [Fintype.sum_bool,abs_of_nonneg hl,abs_of_nonneg hr] using hh
  · simp [abs_of_nonneg hm]
  · simp [abs_of_nonneg (add_nonneg hl hm)]
    exact sub_le_iff_le_add.mp (le_max_left (b-(m+D)) 0)
  · rw [Fintype.sum_bool]
    simp only [↓reduceIte,Bool.false_eq_true,zero_sub,abs_neg,abs_of_nonneg hm,sub_zero,
      abs_of_nonneg hr]
    exact (sub_le_iff_le_add.mp (le_max_left (z-(m+D)) 0)).trans_eq (add_comm _ _)

theorem HubSplit.of_signs {I : Type*} [Fintype I] (x y c : I → ℤ)
    (hx : ((∑ i, |x i + y i| : ℤ) : ℝ) ≤ a)
    (hb : b ≤ ∑ i, ((|x i| : ℤ) : ℝ))
    (hz : z ≤ ∑ i, ((|y i| : ℤ) : ℝ))
    (hc : ∀ i, 0 ≤ c i) (hd : ∑ i, (c i : ℝ) ≤ m+D)
    (he : ∀ i, |x i - y i| ≤ 2*c i + 1) :
    HubSplit a b z m D := by
  have hh (i) := Fragments.side_budget (hc i) (he i)
  have hl := sum_le_sum (s := univ) (fun i _ => (hh i).2.1)
  have hr := sum_le_sum (s := univ) (fun i _ => (hh i).2.2)
  have hs := sum_le_sum (s := univ) (fun i _ => (hh i).1)
  rw [sum_add_distrib] at hl hr
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hs
  rw [← Int.cast_sum] at hb hz hd
  refine HubSplit.of_spread ((Int.cast_nonneg.mpr (sum_nonneg fun _ _ =>
    abs_nonneg _)).trans hx) ((Int.cast_nonneg.mpr (sum_nonneg fun i _ =>
    hc i)).trans hd) ?_ ?_ ?_
  · apply hb.trans
    exact (Int.cast_le (R := ℝ) |>.mpr hl).trans (by rw [Int.cast_add]; gcongr)
  · apply hz.trans
    exact (Int.cast_le (R := ℝ) |>.mpr hr).trans (by rw [Int.cast_add]; gcongr)
  · apply (add_le_add hb hz).trans
    rw [← Int.cast_add]
    apply (Int.cast_le (R := ℝ) |>.mpr hs).trans
    rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    gcongr

end LinearArboricity.Payment
