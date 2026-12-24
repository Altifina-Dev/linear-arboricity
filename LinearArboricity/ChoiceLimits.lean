import LinearArboricity.ChoiceEvents
import LinearArboricity.ChoicePrecision

/-! Degree bounds read from successful rank tests. -/

open scoped Classical
open Finset SimpleGraph Real

namespace LinearArboricity.Cycles.Ranks

open Sampling LocalLemma

attribute [local instance 2500] rankDec

universe u

variable {V : Type u} [Fintype V] {n r : ℕ} {h μ : ℝ} {M : SimpleGraph V}
    {A T : Fin n → SimpleGraph V} {z : Draw V r}

def Success (M : SimpleGraph V) (T : Fin n → SimpleGraph V) (h μ : ℝ) (z : Draw V r) : Prop :=
  ∀ i, |count M T i z - mean (weight (fun _ : Sym2 V ↦ mass r)) (count M T i)| ≤ μ / h^18

theorem Success.labels (good : Success M T h μ z) (s : Size h μ r) (th : Thinned A T h μ)
    (hm : ∀ x, M.degree x ≤ 1)
    (he : ∀ j x y, (T j).Adj x y → x ∈ M.support ∧ y ∈ M.support ∧ ¬M.Adj x y)
    (j : Fin n) :
    (1 - 1/h^6) * (μ / (2*r)) ≤ ((restrict M z (T j)).edgeFinset.card : ℝ) ∧
    ((restrict M z (T j)).edgeFinset.card : ℝ) ≤ (1 + 1/h^6) * (μ / (2*r)) := by
  have hr : 0 < r := by exact_mod_cast s.rpos
  have hg := good (.inl j)
  rw [label_mean hm hr T he] at hg
  rw [restrict_count]
  change (1 - 1/h^6) * (μ / (2*r)) ≤ count M T (.inl j) z ∧
    count M T (.inl j) z ≤ (1 + 1/h^6) * (μ / (2*r))
  refine ⟨s.label_lower (th.labels_low j) hg, s.high (th.labels_high j) ?_⟩
  have hb : (1 - 1 / (r : ℝ)) / (2*r) ≤ 1 / (2 * r) :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (T j).edgeFinset.card)
  linarith only [hc, (abs_le.mp hg).2]

theorem Success.ends (good : Success M T h μ z) (s : Size h μ r) (th : Thinned A T h μ)
    (sep : Pairwise fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet) (x : V) :
    ((∑ j, (restrict M z (T j)).degree x : ℕ) : ℝ) ≤ (1 + 1/h^6) * (μ / (2*r)) := by
  let R (j) := restrict M z (T j)
  have hs : Pairwise fun i j ↦ Disjoint (R i).edgeSet (R j).edgeSet :=
    fun i j hij ↦ (sep hij).mono (edgeSet_mono (restrict_le _ _ _)) (edgeSet_mono (restrict_le _ _ _))
  have hr : 0 < r := by exact_mod_cast s.rpos
  have hp := s.pos
  have hu := s.mass_pos
  have hsub (y) (hy : y ∈ around R x) : y ∈ around T x ∧ Next (state M z x) (state M z y) := by
    obtain ⟨j, hj⟩ := around_mem.mp hy
    exact ⟨around_mem.mpr ⟨j, hj.1⟩, hj.2⟩
  change ((∑ j, (R j).degree x : ℕ) : ℝ) ≤ _
  rw [← around_count hs]
  by_cases hn : (around R x).Nonempty
  · obtain ⟨y, hy⟩ := hn
    have hg := good (.inr (x, state M z y))
    rw [end_mean M hr] at hg
    have hc : ((around R x).card : ℝ) ≤ count M T (.inr (x, state M z y)) z := by
      letI : DecidableEq (State r) := fun _ _ ↦ Classical.propDecidable _
      refine Nat.cast_le.mpr (card_le_card ?_)
      intro w hw
      exact mem_filter.mpr ⟨(hsub w hw).1, next_unique (hsub w hw).2 (hsub y hy).2⟩
    refine le_trans hc (s.high (a := (around T x).card) ?_ ?_)
    · exact (Nat.cast_le.mpr (around_bound T x)).trans (th.ends x)
    · linarith only [(abs_le.mp hg).2]
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    positivity

end LinearArboricity.Cycles.Ranks
