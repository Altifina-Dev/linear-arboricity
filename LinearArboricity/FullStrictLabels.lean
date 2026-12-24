import LinearArboricity.FullStrictEnds
import LinearArboricity.FullStrictFilter

/-! Literal exclusions in §11.2.1. For a fixed edge, count the
colors giving a real path with these two ends, independently of
whether the ends are tokens or which expander owns either token. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks
open Payment.Ends LinearArboricity.Scale

universe u

variable {V I : Type u} [Fintype V] {k d : ℕ} {F : Fin k → SimpleGraph V}
    {R : I → Fin k → V → Finset (Tip F)} {T : I → Payment.Task V k}
    {i : I} {u v : V} {q t : ℝ}

noncomputable def strictLabels (T : I → Payment.Task V k) (F : Fin k → SimpleGraph V)
    (R : I → Fin k → V → Finset (Tip F)) (d : ℕ) (i : I) : SimpleGraph V where
  Adj u v := (T i).R.Adj u v ∧ agrees T R d i u v ∧
    ((pathColors F u v).card : ℝ) ≤ k / √(L4 d)
  symm _ _ h := ⟨h.1.symm,agrees_swap h.2.1,
    by unfold pathColors; rw [clashes_swap]; exact h.2.2⟩
  loopless _ h := h.1.ne rfl

/-- This characterization of the surviving labels refers only to
the free graph, the product test and the paths of real edges. -/
theorem strictLabels_iff :
    (strictLabels T F R d i).Adj u v ↔ (T i).R.Adj u v ∧
      |joint R i u v / 4 - k * propShare T d i u * propShare T d i v| ≤ 2 * k / √(L4 d) ∧
      ((univ.filter fun c => ∃ p : (F c).Walk u v, p.IsPath ∧ (F c).degree u ≤ 1 ∧
        (F c).degree v ≤ 1).card : ℝ) ≤ k / √(L4 d) := by
  change (_ ∧ _ ∧ _) ↔ _
  refine and_congr_right fun he => and_congr_right fun _ => ?_
  have hh : pathColors F u v = univ.filter fun c => ∃ p : (F c).Walk u v,
      p.IsPath ∧ (F c).degree u ≤ 1 ∧ (F c).degree v ≤ 1 := by
    ext c
    simp only [mem_filter,mem_univ,true_and]
    exact mem_pathColors he.ne
  rw [hh]

theorem Post.strict_filter (h : Post T (mates F) R d q t) [NeZero k]
    (hf : ∀ c v, (F c).degree v ≤ 2)
    (hp : ∀ i c v, ∀ x ∈ R i c v, x.1 = c ∧ x.2.1 = v) :
    LabelFilter T (mates F) R d (strictLabels T F R d) := by
  constructor
  · intro i u v he
    exact ⟨he.1,he.2.1,(Nat.cast_le.mpr (card_le_card (token_subset hp i u v))).trans he.2.2⟩
  · intro i u
    obtain ⟨B,h₁,h₂⟩ := h.pair_error i u
    let C := univ.filter fun v => (k:ℝ) / √(L4 d) < (pathColors F u v).card
    have hs : (T i).R.neighborFinset u \ (strictLabels T F R d i).neighborFinset u ⊆ B ∪ C := by
      intro v hv
      obtain ⟨hl,hr⟩ := mem_sdiff.mp hv
      rw [mem_neighborFinset] at hl hr
      by_cases hh : v ∈ B
      · exact mem_union_left _ hh
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
        exact lt_of_not_ge fun hz => hr ⟨hl,h₂ v ((h.data i).free hl) hh,hz⟩
    refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))) ?_
    rw [Nat.cast_add]
    exact add_le_add h₁ (many_paths hf (Real.sqrt_pos.mpr h.large.pos) u)

end LinearArboricity.Cycles.StageRanks
