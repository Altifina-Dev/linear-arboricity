import LinearArboricity.Marks
import Mathlib.Data.Fintype.BigOperators

/-! One mark per full block with simultaneous control at every hub. -/

open Finset
open scoped Classical

namespace LinearArboricity.Marks

universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J] {s : ℕ}

omit [Fintype J] in
theorem expected (hub : I × ℕ → J) (j : J) (n : I → ℕ) (s : ℕ) :
    (∑ b : ↥(blocks n s), ∑ _k ∈ univ.filter (fun k : Fin s => hub (atVisit b k) = j),
      1 / (s : ℝ)) ≤ (((visits n).filter fun a => hub a = j).card : ℝ) / s := by
  have he : (∑ b : ↥(blocks n s), ∑ _k ∈ univ.filter (fun k : Fin s => hub (atVisit b k) = j),
      1 / (s : ℝ)) = ∑ _p ∈ hit hub j n s, 1 / (s : ℝ) := by
    simp only [hit,sum_filter,Fintype.sum_prod_type]
  rw [he,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hit_le hub j n s)) (by positivity)

structure Marked (n : I → ℕ) (hub : I × ℕ → J) (s : ℕ) (M : Finset (I × ℕ)) : Prop where
  valid : M ⊆ visits n
  full : ∀ i b, b < n i / s → ∃ k < s, (i,b * s + k) ∈ M
  counts : ∀ j, (M.filter fun a => hub a = j).card ≤
    ⌈(((visits n).filter fun a => hub a = j).card : ℝ) / s⌉₊

theorem mark_visits (n : I → ℕ) (hub : I × ℕ → J) (hs : 0 < s) :
    ∃ M, Marked n hub s M := by
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨f,_,hc⟩ := Balance.balanced_choice (fun _ : ↥(blocks n s) => fun _ : Fin s => 1 / (s : ℝ))
    (fun b k => hub (atVisit b k)) (fun _ _ => by positivity) (fun _ => by simp [hp.ne'])
  let z (b : ↥(blocks n s)) := atVisit b (f b)
  refine ⟨univ.image z, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact atVisit_mem _ _
  · intro i b hb
    let B : ↥(blocks n s) := ⟨(i,b),mem_visits.mpr hb⟩
    exact ⟨(f B).val,(f B).isLt,mem_image.mpr ⟨B,mem_univ _,rfl⟩⟩
  · intro j
    rw [filter_image]
    exact card_image_le.trans ((hc j).trans (Nat.ceil_mono (expected hub j n s)))

end LinearArboricity.Marks
