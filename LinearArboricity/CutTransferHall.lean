import LinearArboricity.CutTransferBasic
import Mathlib.Combinatorics.Hall.Finite

/-!
# Perfect matchings between balanced layers

The smaller of the cut and its complement controls the Hall inequality.
The same proof gives a weighted neighborhood inequality for general masses.
-/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {U V X Y : Type*} [Fintype X] [Fintype Y] {L : Side U X} {R : Side V Y}
    {W : U → V → ℝ} {μ γ ε : ℝ} {T : Finset X} {S : Finset Y}

omit [Fintype X] [Fintype Y] in
theorem rect_zero (h : ∀ x ∈ T, ∀ y ∈ S, W (L.row x) (R.row y) = 0) :
    rect W L R T S = 0 := by
  refine sum_eq_zero fun x hx ↦ mul_eq_zero_of_right _ ?_
  exact sum_eq_zero fun y hy ↦ by rw [h x hx y hy, zero_mul]

theorem Expands.hall_small (a : Expands W L R γ) (b : Balanced W L R ε) (h : ε ≤ γ)
    (hz : rect W L R T Sᶜ = 0)
    (hm : total L T + total R S ≤ total L Tᶜ + total R Sᶜ) : total L T ≤ total R S := by
  have he := a T S
  rw [min_eq_left hm, crossing, hz, zero_add] at he
  have hf : rect W L R T S + rect W L R Tᶜ S = rect W L R univ S :=
    sum_add_sum_compl _ _
  have hl := (b.left.row_bounds T).1
  have hr := (b.column_bounds S).2
  rw [← rect_split_left W L R T S, hz] at hl
  linarith only [hf, hl, hr, he, mul_le_mul_of_nonneg_right h
    (add_nonneg (total_nonneg L T) (total_nonneg R S))]

theorem Expands.hall (a : Expands W L R γ) (b : Balanced W L R ε) (h : ε ≤ γ)
    (hm : total L univ = total R univ) (hz : rect W L R T Sᶜ = 0) : total L T ≤ total R S := by
  rcases le_total (total L T + total R S) (total L Tᶜ + total R Sᶜ) with he | he
  · exact a.hall_small b h hz he
  · have hh := a.swap.hall_small b.swap h (T := Sᶜ) (S := Tᶜ)
      (by rw [compl_compl, ← rect_swap]; exact hz)
      (by rw [compl_compl, compl_compl]; linarith only [he])
    have hl : total L T + total L Tᶜ = total L univ := sum_add_sum_compl _ _
    have hr : total R S + total R Sᶜ = total R univ := sum_add_sum_compl _ _
    linarith only [hh, hl, hr, hm]

omit [Fintype X] in
theorem constant_total (h : ∀ x, L.mass x = μ) (T : Finset X) :
    total L T = T.card * μ := by simp [total, h]

theorem Expands.matching (a : Expands W L R γ) (b : Balanced W L R ε) (h : ε ≤ γ)
    (hc : Fintype.card X = Fintype.card Y) (hp : 0 < μ)
    (hl : ∀ x, L.mass x = μ) (hr : ∀ y, R.mass y = μ) :
    ∃ e : X ≃ Y, ∀ x, W (L.row x) (R.row (e x)) ≠ 0 := by
  have hm : total L univ = total R univ := by rw [constant_total hl, constant_total hr,
    card_univ, card_univ, hc]
  let N (x : X) := univ.filter fun y ↦ W (L.row x) (R.row y) ≠ 0
  have hh (T : Finset X) : T.card ≤ (T.biUnion N).card := by
    have hz : rect W L R T (T.biUnion N)ᶜ = 0 := by
      refine rect_zero fun x hx y hy ↦ ?_
      by_contra hn
      exact mem_compl.mp hy (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hn⟩⟩)
    have he := a.hall b h hm hz
    rw [constant_total hl, constant_total hr, mul_le_mul_iff_left₀ hp] at he
    exact_mod_cast he
  obtain ⟨f, hf, he⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hh
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hc⟩
  exact ⟨Equiv.ofBijective f hb, fun x ↦ (mem_filter.mp (he x)).2⟩

end LinearArboricity.Cut
