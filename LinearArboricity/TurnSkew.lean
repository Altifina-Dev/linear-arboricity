import LinearArboricity.TurnCharge

/-! Forgetting orientations can only decrease the charge. A
balanced orientation does not change it. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable (l) (j : J) (i : I)

omit [Fintype I] [Fintype V] [Fintype J]

theorem tilt_eq : tilt l j i = Channel.diff l j i true - Channel.diff l j i false := by
  simp only [Channel.diff,votes,card_filter,Nat.cast_sum,tilt,cols,sum_filter,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  by_cases hj : l.col z = j
  · by_cases hi : l.grp z = i
    · cases hd : l.dir z <;> cases hs : l.side (l.col z) (l.vtx z) <;>
        simp only [Labels.half,sign,hj,hi,hd] at hs ⊢ <;> norm_num [value,hs]
    · simp [hi]
  · simp [hj]

theorem diff_eq :
    ∑ z ∈ cols l i j, value (l.dir z) = Channel.diff l j i true + Channel.diff l j i false := by
  simp only [Channel.diff,votes,card_filter,Nat.cast_sum,cols,sum_filter,
    ← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases hj : l.col z = j
  · by_cases hi : l.grp z = i
    · cases hd : l.dir z <;> cases ht : l.half z <;> norm_num [value,hj,hi,hd,ht]
    · simp [hi]
  · simp [hj]

theorem skew_le : skew l j i ≤ loss l j i := by
  rw [loss,Fintype.sum_bool,← Int.cast_add,skew,tilt_eq]
  exact Int.cast_le.mpr (abs_sub _ _)

theorem loss_le (h : |∑ z ∈ cols l i j, value (l.dir z)| ≤ 1) :
    loss l j i ≤ skew l j i := by
  rw [loss,Fintype.sum_bool,← Int.cast_add,skew,tilt_eq,Int.cast_le]
  rw [diff_eq] at h
  simp only [abs_eq_max_neg] at h ⊢
  omega

end LinearArboricity.Channel.Turn
