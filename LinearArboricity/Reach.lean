import LinearArboricity.Flexible
import LinearArboricity.PointCharge

/-! Locality of the flexible walk. A copy can contribute to the last
step only if it can be reached in the allotted number of steps. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {F H : SimpleGraph V} {h z d u : V → ℝ}
    {α : ℝ} {m n : ℕ}

open Body

variable {J : Type*} [Fintype J] {L : V → V → Option J} {x y : V} {D : ℕ}

theorem reachable (hs : steps (walk F h) n x y ≠ 0) : y ∈ ball F x n := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  induction n generalizing x with
  | zero =>
    rw [steps] at hs
    have := of_not_not fun h => hs (if_neg h)
    subst y
    exact ⟨.nil,by simp⟩
  | succ n ih =>
    rw [steps] at hs
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hs
    have ha : F.Adj x z := by
      by_contra hn
      simp [walk,hn] at hz
    obtain ⟨p,hp⟩ := ih (right_ne_zero_of_mul hz)
    exact ⟨p.cons ha,by rw [SimpleGraph.Walk.length_cons]; omega⟩

noncomputable def labels (L : V → V → Option J) (z : V) :=
  univ.filter fun e => z ∈ ends L e

theorem support_le (hd : ∀ v, F.degree v ≤ D)
    (hl : ∀ z, (labels L z).card ≤ D) (n : ℕ) (x : V) :
    (univ.filter fun e => 0 < charge (walk F h) n x L e).card ≤
      (D+1)^n * D := by
  apply le_trans (b := ((ball F x n).biUnion (labels L)).card)
  · apply card_le_card
    intro e he
    obtain ⟨z,hz,hp⟩ := touches (mem_filter.mp he).2
    exact mem_biUnion.mpr ⟨z,reachable hp,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  apply le_trans card_biUnion_le
  apply le_trans (sum_le_sum (s := ball F x n) (fun z _ => hl z))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (ball_le hd _ _)

omit [Fintype J] in
theorem overlap_le (hd : ∀ v, F.degree v ≤ D) {e : J}
    (hl : (ends L e).card ≤ 2) (n : ℕ) :
    (univ.filter fun x => 0 < charge (walk F h) n x L e).card ≤ 2 * (D+1)^n := by
  apply le_trans (b := ((ends L e).biUnion fun z => ball F z n).card)
  · apply card_le_card
    intro x hx
    obtain ⟨z,hz,hp⟩ := touches (mem_filter.mp hx).2
    obtain ⟨_,p,hp⟩ := mem_filter.mp (reachable hp)
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,p.reverse,by simpa using hp⟩⟩
  apply le_trans card_biUnion_le
  apply le_trans (sum_le_sum (s := ends L e) (fun z _ => ball_le hd n z))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hl

end LinearArboricity.Diffusion
