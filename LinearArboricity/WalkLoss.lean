import LinearArboricity.LastStep

/-! Each transfer can only decrease the probabilities of earlier visits.
In the last step its full weight is lost. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

variable {h h' : V → ℝ} {x : V} {U : Finset V}
    {J : Type*} {L : V → V → Option J} {B : Finset J}

theorem mass_last (T : V → V → ℝ) (n : ℕ) (x : V) :
    ∑ y, steps T (n+1) x y = ∑ z, ∑ y, steps T n x z * T z y := by
  simp_rw [steps_last]
  rw [sum_comm]

theorem removed (c : Chain T h) (r : Chain R h') (hl : ∀ x y, R x y ≤ T x y)
    (ht : ∀ z y, moved B (L z y) → R z y = 0) (n : ℕ) (x : V) :
    (∑ y, steps R (n+1) x y) + ∑ e ∈ B, charge T n x L e ≤ ∑ y, steps T (n+1) x y := by
  rw [mass_last,mass_last,charge_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  split
  · rename_i he
    rw [ht z y he,mul_zero,zero_add]
  · rw [add_zero]
    exact mul_le_mul (steps_mono r.nonneg hl _ _ _) (hl _ _) (r.nonneg _ _)
      (steps_pos c.nonneg _ _ _)

theorem loss (c : Chain T h) (r : Chain R h') (hl : ∀ x y, R x y ≤ T x y)
    (ht : ∀ z y, moved B (L z y) → R z y = 0)
    (hd : δ ≤ 1/2)
    (hb : 1/2 ≤ ∑ y, steps T (n+1) x y → δ ≤ ∑ e ∈ B, charge T n x L e) :
    ∑ y, steps R (n+1) x y ≤ 1 - δ := by
  by_cases hh : 1/2 ≤ ∑ y, steps T (n+1) x y
  · linarith only [removed c r hl ht n x,hb hh,c.power (n+1) x]
  have hw := sum_le_sum (s := univ) (fun y _ => steps_mono r.nonneg hl (n+1) x y)
  linarith only [hw,hh,hd]

theorem charge_le (c : Chain T h) (L : V → V → Option J) (B : Finset J) (n : ℕ) (x : V) :
    ∑ e ∈ B, charge T n x L e ≤ 1 := by
  apply le_trans _ (c.power (n+1) x)
  rw [mass_last,charge_sum]
  refine sum_le_sum fun z _ => sum_le_sum fun y _ => ?_
  split
  · exact le_rfl
  · exact mul_nonneg (steps_pos c.nonneg _ _ _) (c.nonneg _ _)

end LinearArboricity.Diffusion
