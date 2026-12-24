import LinearArboricity.SmoothError
import LinearArboricity.WalkTransfer

/-! The read sets for the walk error are balls in the flexible graph.
The tests involve only assignments on the incident nonflexible edges. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Body

universe u

variable {V J : Type u} [Fintype V] [Fintype J] {F : SimpleGraph V} {h : V → ℝ}
    {S : V → Finset J} {D K : ℕ} {a b : ℝ} {x : V}

structure ErrorRows (F : SimpleGraph V) (h : V → ℝ) (S : V → Finset J) (D : ℕ) : Prop where
  flex : Flexible F h
  spread : ∀ x y, steps (walk F h) (time D) x y ≤ 1 / (D : ℝ)^(20*Transfer.r0)
  degree : ∀ x, F.degree x ≤ D
  size : ∀ x, (S x).card ≤ D
  pairs : ∀ j, (sites S j).card ≤ 2

omit [Fintype J] in
theorem ErrorRows.small (a : ErrorRows F h S D) (g : Transfer.Large K D) (x : V)
    (j : J) : 0 ≤ coeff F h S (time D) x j ∧
      coeff F h S (time D) x j ≤ 1 / Transfer.scale D^10 := by
  have hp := a.flex.pos
  have hn := steps_pos a.flex.chain.nonneg
  refine ⟨sum_nonneg (fun y _ => div_nonneg (hn _ _ _) (hp y).le),?_⟩
  apply le_trans _ (scale_small g)
  apply le_trans (b := ∑ _y ∈ sites S j, 1 / (D : ℝ)^(20*Transfer.r0))
  · exact sum_le_sum fun y _ =>
      (div_le_self (hn _ _ _) (a.flex.unit y)).trans (a.spread x y)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast a.pairs j) (by positivity)

omit [Fintype J] in
theorem ErrorRows.sum (a : ErrorRows F h S D) (x : V) :
    ∑ j ∈ region F S (time D) x, coeff F h S (time D) x j ≤ D := by
  have he := exchange S (fun _ => 1) h x F (time D)
  simp only [mul_one,sum_const,nsmul_eq_mul] at he
  rw [he]
  have c := a.flex.chain
  apply le_trans (b := ∑ y, steps (walk F h) (time D) x y * D)
  · refine sum_le_sum fun y _ => mul_le_mul
      (div_le_self (steps_pos c.nonneg _ _ _) (a.flex.unit y))
      (Nat.cast_le.mpr (a.size y)) (Nat.cast_nonneg _) (steps_pos c.nonneg _ _ _)
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) (c.power _ _)

omit [Fintype J] in
theorem ErrorRows.read (a : ErrorRows F h S D) (n : ℕ) (x : V) :
    (region F S n x).card ≤ (D+1)^n * D := by
  apply le_trans card_biUnion_le
  apply le_trans (sum_le_sum (s := ball F x n) (fun z _ => a.size z))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (ball_le a.degree _ _)

omit [Fintype J] in
theorem ErrorRows.overlap (a : ErrorRows F h S D) (n : ℕ) (j : J) :
    (univ.filter fun x => j ∈ region F S n x).card ≤ 2 * (D+1)^n := by
  apply le_trans (b := ((sites S j).biUnion fun z => ball F z n).card)
  · apply card_le_card
    intro x hx
    obtain ⟨z,hz,hp⟩ := mem_biUnion.mp (mem_filter.mp hx).2
    obtain ⟨_,p,hq⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hp⟩,
      mem_filter.mpr ⟨mem_univ _,p.reverse,by simpa using hq⟩⟩
  apply le_trans card_biUnion_le
  apply le_trans (sum_le_sum (s := sites S j) (fun z _ => ball_le a.degree n z))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (a.pairs j)

end LinearArboricity.Splitting
