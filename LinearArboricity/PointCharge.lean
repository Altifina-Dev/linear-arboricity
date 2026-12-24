import LinearArboricity.WalkLoss

/-! A label has at most two possible starting copies. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

variable {h h' : V → ℝ} {x : V} {U : Finset V}
    {J : Type*} {L : V → V → Option J} {B : Finset J}

noncomputable def ends (L : V → V → Option J) (e : J) :=
  univ.filter fun z => ∃ y, L z y = some e

theorem point_charge (c : Chain T h) (e : J)
    (he : (ends L e).card ≤ 2) (ha : 0 ≤ a)
    (hspread : ∀ z, steps T n x z ≤ a) : charge T n x L e ≤ 2*a := by
  let f (z : V) := ∑ y, if L z y = some e then steps T n x z * T z y else 0
  have hz (z : V) (_ : z ∈ univ) (ho : z ∉ ends L e) : f z = 0 :=
    sum_eq_zero fun y _ => if_neg (fun h => ho (mem_filter.mpr ⟨mem_univ _,y,h⟩))
  change ∑ z, f z ≤ _
  rw [← sum_subset (subset_univ (ends L e)) hz]
  apply le_trans (b := ∑ _z ∈ ends L e, a)
  · apply sum_le_sum
    intro z _
    have hp := steps_pos c.nonneg n x z
    apply le_trans (b := ∑ y, steps T n x z * T z y)
    · apply sum_le_sum
      intro y _
      split
      · exact le_rfl
      · exact mul_nonneg hp (c.nonneg z y)
    rw [← mul_sum]
    exact (mul_le_of_le_one_right hp (c.mass z)).trans (hspread z)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) ha

theorem touches {e : J} (hp : 0 < charge T n x L e) :
    ∃ z ∈ ends L e, steps T n x z ≠ 0 := by
  by_contra! h
  apply hp.ne'
  apply sum_eq_zero
  intro z _
  apply sum_eq_zero
  intro y _
  split
  · rename_i he
    have hh := h z (mem_filter.mpr ⟨mem_univ _,y,he⟩)
    rw [hh,zero_mul]
  · rfl

end LinearArboricity.Diffusion
