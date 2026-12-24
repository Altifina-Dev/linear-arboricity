import LinearArboricity.ChoiceLimits
import LinearArboricity.ChoiceDepend
import LinearArboricity.ChoiceReduction

/-! The initial rank restriction in §6.2, including both random choices. -/

open scoped Classical
open Finset SimpleGraph Real

namespace LinearArboricity.Cycles

open Sampling LocalLemma

universe u

namespace Ranks

attribute [local instance 2500] rankDec

variable {V : Type u} [Fintype V] {n r : ℕ} {h μ : ℝ} {M : SimpleGraph V}
    {A T : Fin n → SimpleGraph V}

theorem success (M : SimpleGraph V) (s : Size h μ r) (th : Thinned A T h μ)
    (ht : ∀ j x, (T j).degree x ≤ 2) : ∃ z : Draw V r, Success M T h μ z := by
  have hr : 0 < r := by exact_mod_cast s.rpos
  have hp := s.pos
  have he : 1 ≤ exp h := Real.one_le_exp_iff.mpr s.pos.le
  let a : State r := (⟨0, hr⟩, false)
  have hw (b : State r) : 0 ≤ mass r b := by unfold mass; positivity
  have hrow (i : Row V n r) : ((read M T i).card : ℝ) ≤ exp (10*h) := by
    refine le_trans (read_bound s th M i) (le_trans ?_ (overlap s.large))
    linarith only [s.upper, s.mass_pos, mul_le_mul_of_nonneg_left he (exp_pos h).le]
  have hq := trivial_baseline (mass r) a hw (mass_sum hr)
  have ht' : 0 ≤ 1 / h^20 ∧ 1 / h^20 * 4 ≤ 1 := by
    have hu : h ≤ h^20 := by
      simpa only [pow_one] using pow_le_pow_right₀ s.one (by decide : 1 ≤ 20)
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    exact ⟨by positivity, by linarith only [hu, s.large]⟩
  have hu (i : Row V n r) : h^2 + (1 / h^20)^2 *
      ((∑ _j ∈ read M T i, (1 : ℝ)) * 4^2) ≤ 1 / h^20 * (μ / h^18) := by
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (read_bound s th M i) (by norm_num)) (by positivity))) s.deviation
  exact concentrate (p := fun _ ↦ mass r) (a := fun _ ↦ a) (q := fun _ ↦ 1)
    (fun _ ↦ hw) (fun _ ↦ mass_sum hr) (fun _ ↦ hq) s.large
    (count M T) (read M T) (fun _ ↦ 4) (fun _ ↦ 1 / h^20) (fun _ ↦ μ / h^18)
    (count_reads M T) (count_changes M T ht) hrow (read_column s th M) (fun _ ↦ ht') hu

end Ranks

theorem rank_restriction : RankRestriction.{u} := by
  refine ⟨100, ?_⟩
  intro h μ hh hm he V fV nV n M A w I fI C m a
  obtain ⟨r, s⟩ := Ranks.size_exists hh hm he
  obtain ⟨T, th⟩ := a.thin hh hm
  obtain ⟨z, hz⟩ := Ranks.success M s th (fun j x ↦
    (degree_le_of_le (th.subset j)).trans (a.pair j x))
  have hl := hz.labels s th a.matching (fun j x y hxy ↦ a.ends j x y (th.subset j hxy))
  have sep : Pairwise fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet :=
    fun i j hij ↦ (a.separate hij).mono (edgeSet_mono (th.subset i)) (edgeSet_mono (th.subset j))
  exact ⟨fun j ↦ Ranks.restrict M z (T j), fun x ↦ Ranks.ht (Ranks.state M z x), μ / (2 * r),
    s.initial, s.controls, fun j ↦ (Ranks.restrict_le _ _ _).trans (th.subset j),
    ⟨fun _ _ hxy ↦ Ranks.fixed_ascends a.matching z hxy, fun _ _ _ hxy ↦ hxy.2⟩,
    fun j ↦ (hl j).1, fun j ↦ (hl j).2, hz.ends s th sep⟩

theorem list_theorem_of_one_round (step : Nibble.OneRound.{u}) : ListTheorem.{u} :=
  list_theorem_of_rounds rank_restriction step

end LinearArboricity.Cycles
