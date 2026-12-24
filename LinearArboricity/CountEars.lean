import LinearArboricity.Records

/-! Counting by induction on the excess. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x : V} {D : ℝ} {w : V → V → ℝ} {m s k g : ℕ}

theorem Weights.count (a : Weights G U w D) (x : V) (s m : ℕ) :
    ((records G U x s m).card : ℝ) ≤ ((m : ℝ)+1)^(3*s) * (2*D)^m := by
  have hd := a.positive
  induction s generalizing m with
  | zero =>
    have hh : records G U x 0 m ⊆ if m = 0 then {({x},∅)} else ∅ := by
      rintro ⟨A,B⟩ hr
      obtain ⟨_,h,he,_⟩ := mem_filter.mp hr
      change Grown G x A B 0 at h
      change B.card = m at he
      cases h
      simp at he
      simp [← he]
    apply le_trans (Nat.cast_le.mpr (card_le_card hh))
    split
    · subst m
      simp
    · rw [card_empty,Nat.cast_zero]
      positivity
  | succ s ih =>
    apply le_trans (Nat.cast_le.mpr (card_le_card a.last))
    let b := ((m : ℝ)+1)^(3*s+2) * (2*D)^m
    apply le_trans (b := ((range (m+1)).card : ℝ) * b)
    · apply union_bound
      intro k hk
      have hkm := Nat.le_of_lt_succ (mem_range.mp hk)
      apply le_trans (union_bound (fun r hr => a.next_le (x := x) (m := m) (k := k)
        (s := s) (r := r) hr))
      apply le_trans (mul_le_mul_of_nonneg_right (ih (m-k)) (by positivity))
      apply le_trans (b := (((m : ℝ)+1)^(3*s) * (2*D)^(m-k)) *
          (((m : ℝ)+1)^2 * (2*D)^k))
      · gcongr
        exact Nat.sub_le _ _
      · rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.sub_add_cancel hkm]
    · dsimp [b]
      rw [card_range,Nat.cast_add,Nat.cast_one,show 3*(s+1) = 3*s+2+1 by omega,
        pow_succ' _ (3*s+2),mul_assoc]

end LinearArboricity.Potential
