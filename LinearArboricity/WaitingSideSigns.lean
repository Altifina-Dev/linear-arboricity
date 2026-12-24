import LinearArboricity.WaitingBlocksBounds

/-! Side differences of each cost-two group before and after the
last split. The active tags have zero sum, and all set-aside tags
are on the same side. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Signs

variable {I : Type*} {S R : Finset I} {f z : I → Bool}

def diff (S : Finset I) (f : I → Bool) := ∑ e ∈ S, value (f e)

noncomputable def branch (S : Finset I) (f z : I → Bool) (b : Bool) :=
  diff (S.filter fun e => z e = b) f

def activeError (R : Finset I) (f z : I → Bool) :=
  |∑ e ∈ R, value (f e)*value (z e)|

structure Active (S : Finset I) (f : I → Bool) (R : Finset I) : Prop where
  subset : R ⊆ S
  balanced : diff R f = 0
  aside : ∃ b, ∀ e ∈ S \ R, f e = b

lemma branch_sum (S : Finset I) (f z : I → Bool) :
    branch S f z true + branch S f z false = diff S f := by
  rw [branch,branch,diff,diff,diff,sum_filter,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun e _ => by cases he : z e <;> simp

lemma branch_sub (S : Finset I) (f z : I → Bool) :
    branch S f z true - branch S f z false = ∑ e ∈ S, value (f e)*value (z e) := by
  rw [branch,branch,diff,diff,sum_filter,sum_filter,← sum_sub_distrib]
  exact sum_congr rfl fun e _ => by cases he : z e <;> simp [value]

lemma Active.effect (h : Active S f R) (z : I → Bool) :
    |branch R f z true| + |branch R f z false| = activeError R f z := by
  have hh := branch_sum R f z
  rw [h.balanced] at hh
  rw [activeError,← branch_sub,show branch R f z true = -(branch R f z false) by omega,
    abs_neg,show -(branch R f z false) - branch R f z false = -(2*branch R f z false) by ring,
    abs_neg,abs_mul,← two_mul]
  norm_num

lemma uniform {b : Bool} (h : ∀ e ∈ R, f e = b) : |diff R f| = R.card := by
  rw [diff,sum_congr rfl (fun e he => congrArg value (h e he)),sum_const,nsmul_eq_mul]
  cases b <;> simp [value]

lemma Active.spread (h : Active S f R) (z : I → Bool) :
    |branch S f z true| + |branch S f z false| ≤ |diff S f| + activeError R f z := by
  obtain ⟨b,hb⟩ := h.aside
  have hs : diff S f = diff (S \ R) f :=
    (sum_sdiff h.subset (f := fun e => value (f e))).symm.trans
      (by rw [show ∑ e ∈ R, value (f e) = 0 from h.balanced,add_zero]; rfl)
  have he (c) : |branch S f z c| ≤
      (((S \ R).filter fun e => z e = c).card:ℤ) + |branch R f z c| := by
    have hh : branch S f z c = branch (S \ R) f z c + branch R f z c := by
      unfold branch diff
      rw [sum_filter,sum_filter,sum_filter,sum_sdiff h.subset]
    have hu := abs_add_le (branch (S \ R) f z c) (branch R f z c)
    rw [hh]
    rwa [branch,uniform (b := b) (fun e he => hb e (mem_filter.mp he).1)] at hu
  have hh : ((S \ R).filter fun e => z e = true).card +
      ((S \ R).filter fun e => z e = false).card = (S \ R).card := by
    rw [card_filter,card_filter,← sum_add_distrib]
    refine Eq.trans (sum_congr rfl (g := fun _ => 1) ?_) (by simp)
    intro e _
    cases h : z e <;> simp
  rw [hs,uniform hb,← h.effect]
  have := he true
  have := he false
  omega

end LinearArboricity.Terminal.Project
