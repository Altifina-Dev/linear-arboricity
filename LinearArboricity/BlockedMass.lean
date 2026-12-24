import LinearArboricity.WalkLoss

/-! The only missing labels are at blocked ends. Counting the two
possible blocked endpoints separately costs at most twice the bound b. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

variable {h h' : V → ℝ} {x : V} {U : Finset V}
    {J : Type*} {L : V → V → Option J} {B : Finset J}

variable [Fintype J]

theorem blocked_charge (c : Chain T h)
    (hl : ∀ z ∉ U, ∀ y ∉ U, T z y ≠ 0 → ∃ j, L z y = some j)
    (n : ℕ) (x : V) :
    ∑ y, steps T (n+1) x y ≤
      (∑ e, charge T n x L e) + (∑ z ∈ U, steps T n x z) +
        ∑ y ∈ U, steps T (n+1) x y := by
  rw [mass_last,charge_sum]
  have h1 : (∑ z ∈ U, steps T n x z) = ∑ z, if z ∈ U then steps T n x z else 0 := by
    rw [← sum_filter]
    simp
  rw [h1]
  have hh : ∑ y ∈ U, steps T (n+1) x y =
      ∑ z, ∑ y ∈ U, steps T n x z * T z y := by
    simp_rw [steps_last]
    rw [sum_comm]
  rw [hh,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have hp := steps_pos c.nonneg n x z
  have hp' (y) : 0 ≤ steps T n x z * T z y := mul_nonneg hp (c.nonneg z y)
  by_cases hz : z ∈ U
  · rw [if_pos hz,← mul_sum]
    exact ((mul_le_of_le_one_right hp (c.mass z)).trans
      (le_add_of_nonneg_left (sum_nonneg fun y _ => by split <;> simp [hp']))).trans
      (le_add_of_nonneg_right (sum_nonneg fun y _ => hp' y))
  rw [if_neg hz,add_zero]
  have h2 : (∑ y ∈ U, steps T n x z * T z y) =
      ∑ y, if y ∈ U then steps T n x z * T z y else 0 := by
    rw [← sum_filter]
    simp
  rw [h2,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hy : y ∈ U
  · rw [if_pos hy]
    exact le_add_of_nonneg_left (by split <;> simp [hp'])
  rw [if_neg hy,add_zero]
  by_cases he : T z y = 0
  · simp [he]
  obtain ⟨j,hj⟩ := hl z hz y hy he
  rw [if_pos (show moved univ (L z y) from ⟨j,mem_univ _,hj⟩)]

theorem clean_mass (c : Chain T h)
    (hl : ∀ z ∉ U, ∀ y ∉ U, T z y ≠ 0 → ∃ j, L z y = some j)
    (hu : ∀ z, ∑ y ∈ U, T z y ≤ 1/16)
    (hn : 0 < n) (hm : 1/2 ≤ ∑ y, steps T (n+1) x y) :
    1/10 ≤ ∑ e, charge T n x L e := by
  linarith only [blocked_charge c hl n x,hm,c.blocked (by norm_num) hu hn x,
    c.blocked (by norm_num) hu (Nat.succ_pos n) x]

end LinearArboricity.Diffusion
