import LinearArboricity.FullLocalPivot

/-! Rounding a matrix with at most four nonzero entries per column.
When a row ceases to be fixed, at most four contributions remain to
be decided, each of magnitude at most two. -/

open Finset
open scoped Classical

namespace LinearArboricity.Separation

variable {I J : Type*}

variable [Fintype I] [Fintype J] {M : I → J → ℝ}

omit [Fintype J] in
private theorem few_rows (B : Finset J) (hb : B.Nonempty)
    (hc : ∀ j, (univ.filter fun i ↦ M i j ≠ 0).card ≤ 4) :
    (univ.filter fun i ↦ 4 < (B.filter fun j ↦ M i j ≠ 0).card).card < B.card := by
  let A := univ.filter fun i ↦ 4 < (B.filter fun j ↦ M i j ≠ 0).card
  have ht : A.card * 5 ≤ B.card * 4 := by
    calc
      _ = ∑ _i ∈ A, 5 := by simp
      _ ≤ ∑ i ∈ A, ∑ j ∈ B, if M i j ≠ 0 then 1 else 0 := by
        apply sum_le_sum
        intro i hi
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        exact (mem_filter.mp hi).2
      _ ≤ ∑ _j ∈ B, 4 := by
        rw [sum_comm]
        apply sum_le_sum
        intro j _
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        exact (card_le_card (filter_subset_filter _ (subset_univ A))).trans (hc j)
      _ = _ := by simp
  change A.card < B.card
  have := card_pos.mpr hb
  omega

omit [Fintype I] in
private theorem close_row (x z : J → ℝ) (i : I)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (hz : ∀ j, z j = 0 ∨ z j = 1)
    (fix : ∀ j ∉ unsettled x, z j = x j)
    (hs : ((unsettled x).filter fun j ↦ M i j ≠ 0).card ≤ 4)
    (hm : ∀ j, |M i j| ≤ 2) :
    |(∑ j, M i j * z j) - ∑ j, M i j * x j| ≤ 8 := by
  let S := (unsettled x).filter fun j ↦ M i j ≠ 0
  rw [← sum_sub_distrib,← sum_subset (subset_univ S) (fun j _ hj ↦ ?_)]
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g := fun _ ↦ (2:ℝ)) (fun j _ ↦ ?_)).trans ?_)
    · rw [← mul_sub,abs_mul]
      have h : |z j - x j| ≤ 1 := by
        obtain ⟨hl,hu⟩ := hx j
        rcases hz j with h|h <;> rw [h,abs_le] <;> constructor <;> linarith
      exact (mul_le_mul (hm j) h (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · rw [sum_const,nsmul_eq_mul]
      have ht : (S.card : ℝ) ≤ 4 := by exact_mod_cast hs
      linarith
  · by_cases h : j ∈ unsettled x
    · have he : M i j = 0 := by_contra fun hn ↦ hj (mem_filter.mpr ⟨h,hn⟩)
      simp [he]
    · rw [fix j h,sub_self]

theorem round_sparse (M : I → J → ℝ) (hc : ∀ j, (univ.filter fun i ↦ M i j ≠ 0).card ≤ 4)
    (hm : ∀ i j, |M i j| ≤ 2) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    ∃ z : J → ℝ, (∀ j, z j = 0 ∨ z j = 1) ∧ (∀ j ∉ unsettled x, z j = x j) ∧
      ∀ i, |(∑ j, M i j * z j) - ∑ j, M i j * x j| ≤ 8 := by
  suffices hh : ∀ n : ℕ, ∀ y : J → ℝ, (∀ j, 0 ≤ y j ∧ y j ≤ 1) →
      (unsettled y).card ≤ n →
      ∃ z : J → ℝ, (∀ j, z j = 0 ∨ z j = 1) ∧ (∀ j ∉ unsettled y, z j = y j) ∧
        ∀ i, |(∑ j, M i j * z j) - ∑ j, M i j * y j| ≤ 8 from
    hh _ x hx le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy hn
    rcases (unsettled y).eq_empty_or_nonempty with h|h
    · refine ⟨y,?_,fun _ _ ↦ rfl,by simp⟩
      intro j
      by_contra! hz
      have hh : j ∈ unsettled y := mem_filter.mpr
        ⟨mem_univ j,lt_of_le_of_ne (hy j).1 hz.1.symm,lt_of_le_of_ne (hy j).2 hz.2⟩
      exact (show j ∉ unsettled y by simp [h]) hh
    obtain ⟨w,hw,fix,less,keep⟩ := pivot _ M y (few_rows _ h hc) hy
    obtain ⟨z,hz,hf,err⟩ := ih _ (less.trans_le hn) w hw le_rfl
    have old (j) (hj : j ∉ unsettled y) : z j = y j := by
      have he := fix j hj
      refine (hf j ?_).trans he
      intro hj'
      exact hj (mem_filter.mpr ⟨mem_univ _,by rw [← he]; exact (mem_filter.mp hj').2⟩)
    refine ⟨z,hz,old,fun i ↦ ?_⟩
    by_cases hi : 4 < ((unsettled y).filter fun j ↦ M i j ≠ 0).card
    · rw [← keep i (mem_filter.mpr ⟨mem_univ _,hi⟩)]
      exact err i
    · exact close_row y z i hy hz old (not_lt.mp hi) (hm i)

end LinearArboricity.Separation
