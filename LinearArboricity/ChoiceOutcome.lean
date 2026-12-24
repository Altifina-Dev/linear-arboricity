import LinearArboricity.ChoiceLoss

/-! Recovering the new degree bounds and the two control inequalities. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cycles.Nibble

open Sampling LocalLemma

universe u

variable {W J Z I : Type u} [Fintype W] [Fintype Z] [Fintype I] {E : J → Finset W} {A : Finset J}
    {k : ℕ} {F : Z → Finset W} {link : J ↪ Z} {h d ε : ℝ} {C : I → Finset W} {m : I → ℝ}
    {z : Z → Bool}

structure Successful (E : J → Finset W) (F : Z → Finset W) (link : J ↪ Z) (A : Finset J)
    (C : I → Finset W) (m : I → ℝ) (h d : ℝ) (k : ℕ) (z : Z → Bool) : Prop where
  degree : ∀ x, |estimate E F A x z - mean (weights Z h k) (estimate E F A x)| ≤ d / (2 * h^6)
  controls : ∀ i b, (C i).Nonempty →
    |tests (C i) (check E F link A b) z -
      mean (weights Z h k) (tests (C i) (check E F link A b))| ≤ m i / h^4

theorem Successful.bounds (g : Successful E F link A C m h d k z)
    (t : Trials E A k F link) (s : Setup E A C m h d) (a : Rates h d ε k)
    (b : Bounds E A C d ε) :
    Bounds E (rest E A (deleted F z)) (fun i ↦ C i \ deleted F z)
      (d * decay h) (ε + 1 / h^6) := by
  have hp := a.hpos
  have hd := a.dpos
  have he : 0 < decay h := exp_pos _
  constructor
  · intro x
    by_cases hx : Alive F z x
    · have h₁ := (abs_le.mp (t.degree_close a s.triple hx (g.degree x))).2
      have h₂ := mul_le_mul_of_nonneg_left (b.upper x) he.le
      linarith only [h₁, h₂]
    · have hz : deg E (rest E A (deleted F z)) x = 0 := by
        apply card_eq_zero.mpr
        refine eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_
        obtain ⟨hj, hx'⟩ := mem_filter.mp hj
        exact disjoint_left.mp (mem_filter.mp hj).2 hx' (mem_deleted.mpr hx)
      have := a.pos
      rw [hz, Nat.cast_zero]
      positivity
  · intro i x hx
    obtain ⟨hx', hh⟩ := mem_sdiff.mp hx
    have hl := not_not.mp (mt mem_deleted.mpr hh)
    have h₁ := (abs_le.mp (t.degree_close a s.triple hl (g.degree x))).1
    have h₂ := mul_le_mul_of_nonneg_left (b.lower i x hx') he.le
    linarith only [h₁, h₂]

theorem Successful.round (g : Successful E F link A C m h d k z)
    (t : Trials E A k F link) (s : Setup E A C m h d) (a : Rates h d ε k)
    (b : Bounds E A C d ε) :
    Round E A C m h d ε (select E F link A z) (deleted F z) := by
  have hp := a.hpos
  refine ⟨filter_subset _ _, t.selected z, t.selected_subset z, g.bounds t s a b, ?_, ?_⟩
  · intro i
    have hm := s.nonneg i
    by_cases hi : (C i).Nonempty
    · have he : ((C i \ deleted F z).card : ℝ) =
          tests (C i) (check E F link A true) z := by
        unfold tests
        have h : C i \ deleted F z = (C i).filter (check E F link A true z) := by
          ext x
          simp [mem_deleted, check]
        rw [h]
      have hu := (abs_le.mp (g.controls i true hi)).2
      rw [t.alive_expectation a] at hu
      rw [he]
      linarith only [hu]
    · rw [not_nonempty_iff_eq_empty.mp hi]
      simp only [empty_sdiff, card_empty, Nat.cast_zero, mul_zero, zero_add]
      positivity
  · intro i
    have hm := s.nonneg i
    by_cases hi : (C i).Nonempty
    · have he : (((C i ∩ deleted F z) \ (select E F link A z).biUnion E).card : ℝ) =
          tests (C i) (check E F link A false) z := by
        unfold tests
        have h : (C i ∩ deleted F z) \ (select E F link A z).biUnion E =
            (C i).filter (check E F link A false z) := by
          ext x
          simp only [mem_sdiff, mem_inter, mem_deleted, mem_filter, check, Lost,
            Bool.false_eq_true, if_false, covered_iff_mem, and_assoc]
        rw [h]
      have hu := (abs_le.mp (g.controls i false hi)).2
      have hv := t.lost_expectation a _ (b.lower i)
      have hc := mul_le_mul_of_nonneg_right (s.scale i) (by positivity : 0 ≤ 4/h^4)
      rw [he]
      simp only [div_eq_mul_inv] at hu hv hc ⊢
      linarith only [hu, hv, hc]
    · rw [not_nonempty_iff_eq_empty.mp hi]
      simp only [empty_inter, empty_sdiff, card_empty, Nat.cast_zero]
      positivity

end LinearArboricity.Cycles.Nibble
