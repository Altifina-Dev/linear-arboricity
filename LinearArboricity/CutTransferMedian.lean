import LinearArboricity.CutTransferBasic

/-! A median of a function on a finite set, allowing repeated values. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {Z : Type*} [Fintype Z]

noncomputable def supportOf (f : Z → ℝ) : Finset Z := univ.filter fun z ↦ 0 < f z

theorem mem_supportOf {f : Z → ℝ} {z : Z} : z ∈ supportOf f ↔ 0 < f z := by
  simp [supportOf]

noncomputable def below (f : Z → ℝ) (c : ℝ) : Finset Z := univ.filter fun z ↦ f z < c
noncomputable def above (f : Z → ℝ) (c : ℝ) : Finset Z := univ.filter fun z ↦ c < f z

theorem median (f : Z → ℝ) : ∃ c : ℝ, (below f c).card ≤ (below f c)ᶜ.card ∧
    (above f c).card ≤ (above f c)ᶜ.card := by
  by_cases hn : (univ : Finset Z).Nonempty
  · let A := univ.filter fun z ↦ (below f (f z)).card ≤ (below f (f z))ᶜ.card
    have ha : A.Nonempty := by
      obtain ⟨z, hz, he⟩ := exists_min_image univ f hn
      have hh : below f (f z) = ∅ := by
        ext w
        simp [below, not_lt.mpr (he w (mem_univ w))]
      exact ⟨z, mem_filter.mpr ⟨hz, by rw [hh]; simp⟩⟩
    obtain ⟨x, hx, hm⟩ := exists_max_image A f ha
    refine ⟨f x, (mem_filter.mp hx).2, ?_⟩
    by_contra! h
    obtain ⟨y, hy, hl⟩ := exists_min_image (above f (f x)) f
      (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h))
    have hh : f x < f y := (mem_filter.mp hy).2
    have he : below f (f y) = (above f (f x))ᶜ := by
      ext z
      simp only [below, above, mem_compl, mem_filter, mem_univ, true_and, not_lt]
      exact ⟨fun hz ↦ le_of_not_gt (fun h' ↦ hz.not_ge
        (hl z (mem_filter.mpr ⟨mem_univ _, h'⟩))), fun hz ↦ hz.trans_lt hh⟩
    have hy' : y ∈ A := mem_filter.mpr ⟨mem_univ _, by rw [he, compl_compl]; exact h.le⟩
    exact hh.not_ge (hm y hy')
  · have he := not_nonempty_iff_eq_empty.mp hn
    exact ⟨0, by simp [below, he], by simp [above, he]⟩

noncomputable def upperPart (f : Z → ℝ) (c : ℝ) (z : Z) := max (f z - c) 0

noncomputable def lowerPart (f : Z → ℝ) (c : ℝ) (z : Z) := max (c - f z) 0

theorem upper_support (f : Z → ℝ) (c : ℝ) :
    supportOf (upperPart f c) = above f c := by
  ext z
  simp [mem_supportOf, upperPart, above]

theorem lower_support (f : Z → ℝ) (c : ℝ) :
    supportOf (lowerPart f c) = below f c := by
  ext z
  simp [mem_supportOf, lowerPart, below]

omit [Fintype Z] in
theorem part_sum (f : Z → ℝ) (c : ℝ) (z : Z) :
    upperPart f c z ^ 2 + lowerPart f c z ^ 2 = (f z - c)^2 := by
  unfold upperPart lowerPart
  rcases le_total (f z) c with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

omit [Fintype Z] in
theorem part_difference (f : Z → ℝ) (c : ℝ) (x y : Z) :
    (upperPart f c x - upperPart f c y)^2 + (lowerPart f c x - lowerPart f c y)^2 ≤
      (f x - f y)^2 := by
  have he (z) : f z = upperPart f c z - lowerPart f c z + c := by
    unfold upperPart lowerPart
    rcases le_total (f z) c with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  have hh : (upperPart f c x - upperPart f c y) * (lowerPart f c x - lowerPart f c y) ≤ 0 := by
    unfold upperPart lowerPart
    rcases le_total (f x) (f y) with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (max_le_max (by linarith) le_rfl))
        (sub_nonneg.mpr (max_le_max (by linarith) le_rfl))
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (max_le_max (by linarith) le_rfl))
        (sub_nonpos.mpr (max_le_max (by linarith) le_rfl))
  rw [he x, he y]
  linarith only [hh]

end LinearArboricity.Cut
