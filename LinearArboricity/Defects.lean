import LinearArboricity.Balance
import LinearArboricity.HeavyComponent

/-! Distribute the defects simultaneously over a level. The number of
components that use a hub is bounded by the number of groups. -/

open Finset
open scoped Classical

namespace LinearArboricity.Separation

universe u v w

variable {I : Type u} {J : Type v} {B : Type w} [Fintype I] [Fintype J] [Fintype B]
    {A : I → Finset J} {g : I → B} {w : J → ℝ} {d : ℝ}

theorem allocate (hd : 0 < d) (hw : ∀ j, 0 ≤ w j)
    (ht : ∀ i, d/100 ≤ ∑ j ∈ A i, w j)
    (hu : ∀ i l, g i = g l → ∀ j ∈ A i, j ∈ A l → i = l) :
    ∃ f : I → J, (∀ i, f i ∈ A i) ∧ ∀ j,
      ((univ.filter fun i => f i = j).card : ℝ) ≤ 100 * Fintype.card B * w j / d + 1 := by
  let t (i : I) := ∑ j ∈ A i, w j
  let p (i : I) (j : J) := if j ∈ A i then w j / t i else 0
  have hp (i : I) : 0 < t i := (by positivity : 0 < d/100).trans_le (ht i)
  have hn (i : I) (j : J) : 0 ≤ p i j := by
    unfold p
    split
    · exact div_nonneg (hw _) (hp _).le
    · exact le_rfl
  have hs (i : I) : ∑ j, p i j = 1 := by
    unfold p
    rw [← sum_filter,show univ.filter (fun j => j ∈ A i) = A i by ext; simp]
    rw [← Body.sum_div]
    exact div_self (hp i).ne'
  let q (j : J) := 100 * Fintype.card B * w j / d
  have hc (j : J) : ∑ i, p i j ≤ (⌈q j⌉₊ : ℝ) := by
    let T := univ.filter (fun i => j ∈ A i)
    have hm : T.card ≤ Fintype.card B := by
      have hh : Set.InjOn g T := by
        intro i hi l hl he
        exact hu i l he j (mem_filter.mp hi).2 (mem_filter.mp hl).2
      rw [← card_image_of_injOn hh]
      exact card_le_univ _
    apply le_trans _ (Nat.le_ceil _)
    unfold p
    rw [← sum_filter]
    calc
      _ ≤ ∑ _i ∈ T, w j / (d/100) :=
        sum_le_sum fun i _ => div_le_div_of_nonneg_left (hw j) (by positivity) (ht i)
      _ ≤ Fintype.card B * (w j / (d/100)) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm)
          (div_nonneg (hw _) (by positivity))
      _ = q j := by unfold q; ring
  obtain ⟨f,hf,he⟩ := Balance.assign (b := fun j => ⌈q j⌉₊) hn hs hc
  refine ⟨f,?_,fun j => (Nat.cast_le.mpr (he j)).trans (Nat.ceil_lt_add_one ?_).le⟩
  · intro i
    by_contra ht
    have hh := hf i
    simp [p,ht] at hh
  · unfold q
    exact div_nonneg (mul_nonneg (by positivity) (hw _)) hd.le

end LinearArboricity.Separation
