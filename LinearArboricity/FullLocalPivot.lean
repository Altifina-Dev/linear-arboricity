import LinearArboricity.Tickets

/-! A rounding direction fixing the sums of fewer rows than
there are undecided variables. Elementary elimination keeps the
argument independent of a choice of basis. -/

open Finset
open scoped Classical

namespace LinearArboricity.Separation

variable {I J : Type*}

private theorem elim_row (A : Finset I) (B : Finset J) (M : I → J → ℝ)
    (h : A.card < B.card) :
    ∃ f : J → ℝ, (∃ j ∈ B, f j ≠ 0) ∧ (∀ j ∉ B, f j = 0) ∧
      ∀ i ∈ A, ∑ j ∈ B, M i j * f j = 0 := by
  induction A using Finset.induction_on generalizing B M with
  | empty =>
    obtain ⟨j,hj⟩ := card_pos.mp h
    refine ⟨fun k ↦ if k = j then 1 else 0,⟨j,hj,by simp⟩,?_,by simp⟩
    exact fun k hk ↦ if_neg (by rintro rfl; contradiction)
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha] at h
    by_cases hz : ∀ j ∈ B, M a j = 0
    · obtain ⟨f,hf,hs,hh⟩ := ih B M (by omega)
      refine ⟨f,hf,hs,fun i hi ↦ ?_⟩
      rcases mem_insert.mp hi with rfl|hi
      · exact sum_eq_zero fun j hj ↦ by rw [hz j hj,zero_mul]
      · exact hh i hi
    push Not at hz
    obtain ⟨x,hx,hp⟩ := hz
    let N := fun i j ↦ M i j - M i x / M a x * M a j
    obtain ⟨f,⟨j,hj,hf⟩,hs,hh⟩ := ih (B.erase x) N (by rw [card_erase_of_mem hx]; omega)
    let t := ∑ k ∈ B.erase x, M a k * f k
    let g := fun k ↦ if k = x then -t / M a x else f k
    have hg (k) (hk : k ∈ B.erase x) : g k = f k := if_neg (mem_erase.mp hk).1
    refine ⟨g,⟨j,(mem_erase.mp hj).2,(hg j hj).symm ▸ hf⟩,?_,?_⟩
    · intro k hk
      rw [show g k = f k from if_neg (by rintro rfl; contradiction)]
      exact hs k fun he ↦ hk (mem_erase.mp he).2
    · intro i hi
      rw [← add_sum_erase _ _ hx,show g x = -t / M a x from if_pos rfl,
        sum_congr (s₂ := B.erase x) (g := fun j ↦ M i j * f j) rfl
          (fun k hk ↦ by rw [hg k hk])]
      rcases mem_insert.mp hi with rfl|hi
      · change M i x * (-t / M i x) + t = 0
        field_simp
        ring
      · have eq := hh i hi
        unfold N at eq
        simp_rw [sub_mul,mul_assoc (M i x / M a x)] at eq
        rw [sum_sub_distrib,← mul_sum,sub_eq_zero] at eq
        rw [eq]
        change M i x * (-t / M a x) + M i x / M a x * t = 0
        ring

noncomputable def unsettled [Fintype J] (x : J → ℝ) :=
  univ.filter fun j ↦ 0 < x j ∧ x j < 1

variable [Fintype J]

theorem pivot (A : Finset I) (M : I → J → ℝ) (x : J → ℝ)
    (h : A.card < (unsettled x).card) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    ∃ y : J → ℝ, (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ (∀ j ∉ unsettled x, y j = x j) ∧
      (unsettled y).card < (unsettled x).card ∧
      ∀ i ∈ A, ∑ j, M i j * y j = ∑ j, M i j * x j := by
  obtain ⟨f,⟨j,hj,hn⟩,hs,hh⟩ := elim_row A (unsettled x) M h
  let S := (unsettled x).filter fun j ↦ f j ≠ 0
  let rate := fun j ↦ if 0 < f j then (1 - x j) / f j else x j / (-f j)
  obtain ⟨p,hp,hmin⟩ := exists_min_image S rate ⟨j,mem_filter.mpr ⟨hj,hn⟩⟩
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨h0,h1⟩ := (mem_filter.mp hp).2
  have ht : 0 < rate p := by
    rcases lt_or_gt_of_ne hp' with h|h
    · rw [show rate p = x p / (-f p) from if_neg h.not_gt]
      exact div_pos h0 (neg_pos.mpr h)
    · rw [show rate p = (1 - x p) / f p from if_pos h]
      exact div_pos (sub_pos.mpr h1) h
  let y := fun j ↦ x j + rate p * f j
  have fix (k) (hk : k ∉ unsettled x) : y k = x k := by simp [y,hs k hk]
  refine ⟨y,?_,fix,?_,?_⟩
  · intro k
    obtain ⟨h0,h1⟩ := hx k
    by_cases hz : f k = 0
    · simpa only [y,hz,mul_zero,add_zero] using hx k
    have hm := hmin k (mem_filter.mpr ⟨by_contra fun hn ↦ hz (hs k hn),hz⟩)
    change rate p ≤ if 0 < f k then (1 - x k) / f k else x k / (-f k) at hm
    change 0 ≤ x k + rate p * f k ∧ x k + rate p * f k ≤ 1
    rcases lt_or_gt_of_ne hz with hk|hk
    · rw [if_neg hk.not_gt,le_div_iff₀ (neg_pos.mpr hk)] at hm
      exact ⟨by linarith only [hm],by linarith only [h1,mul_neg_of_pos_of_neg ht hk]⟩
    · rw [if_pos hk,le_div_iff₀ hk] at hm
      exact ⟨by positivity,by linarith only [hm]⟩
  · apply card_lt_card
    refine ⟨fun k hk ↦ by_contra fun hn ↦ ?_,fun hn ↦ ?_⟩
    · exact hn (mem_filter.mpr ⟨mem_univ _,by rw [← fix k hn]; exact (mem_filter.mp hk).2⟩)
    · obtain ⟨hl,hu⟩ := (mem_filter.mp (hn hp)).2
      rcases lt_or_gt_of_ne hp' with he|he
      · have hz : y p = 0 := by
          unfold y rate
          rw [if_neg he.not_gt]
          field_simp
          ring
        exact hl.ne hz.symm
      · have hz : y p = 1 := by
          unfold y rate
          rw [if_pos he,div_mul_cancel₀ _ he.ne']
          ring
        exact hu.ne hz
  · intro i hi
    have hz : ∑ j, M i j * f j = 0 := by
      rw [← sum_subset (subset_univ (unsettled x))
        (fun k _ hk ↦ by rw [hs k hk,mul_zero]),hh i hi]
    simp_rw [y,mul_add,mul_left_comm (M i _) (rate p)]
    rw [sum_add_distrib,← mul_sum,hz,mul_zero,add_zero]

end LinearArboricity.Separation
