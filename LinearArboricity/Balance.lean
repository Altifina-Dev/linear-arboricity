import Mathlib.Combinatorics.Hall.Finite
import LinearArboricity.LocalLemma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Balanced choice in §3. Hall's theorem applied to copies of each column
gives the choices and avoids an auxiliary network. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J] {w : I → J → ℝ}
    {b : J → ℕ}

noncomputable def targets (w : I → J → ℝ) (i : I) := univ.filter fun j => 0 < w i j

theorem sufficient (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = 1)
    (hc : ∀ j, ∑ i, w i j ≤ b j) (S : Finset I) :
    S.card ≤ ∑ j ∈ S.biUnion (targets w), b j := by
  let T := S.biUnion (targets w)
  have he (i) (hi : i ∈ S) : ∑ j ∈ T, w i j = 1 := by
    rw [← hr i]
    refine sum_subset (subset_univ _) ?_
    intro j _ hj
    exact le_antisymm (le_of_not_gt fun h =>
      hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩)) (hw i j)
  have hh : (S.card : ℝ) ≤ ∑ j ∈ T, (b j : ℝ) := by
    calc
      _ = ∑ _ ∈ S, (1 : ℝ) := by simp
      _ = ∑ i ∈ S, ∑ j ∈ T, w i j := sum_congr rfl fun i hi => (he i hi).symm
      _ = ∑ j ∈ T, ∑ i ∈ S, w i j := sum_comm
      _ ≤ _ := sum_le_sum fun j _ => le_trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw i j)) (hc j)
  exact_mod_cast hh

theorem assign (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = 1)
    (hc : ∀ j, ∑ i, w i j ≤ b j) :
    ∃ f : I → J, (∀ i, 0 < w i (f i)) ∧ ∀ j, (univ.filter fun i => f i = j).card ≤ b j := by
  let slots (j : J) : Finset (Fin (b j)) := univ
  let T i := (targets w i).sigma slots
  have hall (S : Finset I) : S.card ≤ (S.biUnion T).card := by
    refine le_trans (sufficient hw hr hc S) ?_
    have he : S.biUnion T = (S.biUnion (targets w)).sigma slots := by
      ext z
      simp only [T, mem_biUnion, mem_sigma]
      aesop
    rw [he, card_sigma]
    simp [slots]
  obtain ⟨g,hg,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  refine ⟨fun i => (g i).1, fun i => (mem_filter.mp (mem_sigma.mp (hs i)).1).2, ?_⟩
  intro j
  let S := univ.filter fun i => (g i).1 = j
  have sub : S.image g ⊆ ({j} : Finset J).sigma slots := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_sigma.mpr ⟨mem_singleton.mpr (mem_filter.mp hi).2, mem_univ _⟩
  have hh := card_le_card sub
  rw [card_image_of_injective S hg, card_sigma, sum_singleton] at hh
  simpa only [slots, card_univ, Fintype.card_fin] using hh

end LinearArboricity.Balance
