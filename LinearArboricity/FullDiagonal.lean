import LinearArboricity.FullExterior

/-! The diagonal argument at the start of §7. A failed bound at
each scale supplies one bad degree at that scale. If several scales
give the same degree, any one of them will do. -/

open Finset SimpleGraph Real Filter
open scoped Classical

namespace LinearArboricity.Cycles.Detach

universe u

private lemma log_grows (a : ℝ) : ∃ D : ℕ, ∀ d : ℕ, D ≤ d → a ≤ log d := by
  obtain ⟨D,h⟩ := exists_nat_gt (exp a)
  refine ⟨D,fun d hd => ?_⟩
  simpa only [log_exp] using log_le_log (exp_pos a) (h.le.trans (Nat.cast_le.mpr hd))

theorem diagonal (P : ℕ → ℝ → Prop)
    (h : ∀ ω : ℕ → ℝ, Tendsto ω atTop atTop →
      (∃ D, ∀ d ≥ D, 3 ≤ ω d ∧ ω d ≤ log d) →
      ∃ D, ∀ d ≥ D, P d (1 / ω d)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ D, ∀ d ≥ D, P d ε := by
  by_contra ht
  push Not at ht
  have bad (j : ℕ) : ∃ d : ℕ, j ≤ d ∧ (j:ℝ)+3 ≤ log d ∧ ¬P d (1/((j:ℝ)+3)) := by
    obtain ⟨D,hD⟩ := log_grows (j+3)
    obtain ⟨d,hd,hp⟩ := ht (1 / ((j:ℝ)+3)) (by positivity) (max j D)
    exact ⟨d,(le_max_left _ _).trans hd,hD d ((le_max_right _ _).trans hd),hp⟩
  choose f hf using bad
  let ω (d : ℕ) := if e : ∃ j, f j = d then (e.choose:ℝ)+3 else log d
  have grow : Tendsto ω atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨N,hN⟩ := exists_nat_gt b
    obtain ⟨D,hD⟩ := log_grows b
    refine eventually_atTop.2 ⟨max D ((range N).sup f + 1),fun d hd => ?_⟩
    dsimp only [ω]
    split
    next e =>
      have hn : N ≤ e.choose := by
        by_contra! hne
        have hle : f e.choose ≤ (range N).sup f := le_sup (mem_range.mpr hne)
        rw [e.choose_spec] at hle
        omega
      exact hN.le.trans ((Nat.cast_le.mpr hn).trans (by linarith))
    next => exact hD d ((le_max_left _ _).trans hd)
  have scales : ∃ D, ∀ d ≥ D, 3 ≤ ω d ∧ ω d ≤ log d := by
    obtain ⟨D,hD⟩ := log_grows 3
    refine ⟨D,fun d hd => ?_⟩
    dsimp only [ω]
    split
    next e =>
      refine ⟨le_add_of_nonneg_left (Nat.cast_nonneg _),?_⟩
      have hh := (hf e.choose).2.1
      rwa [e.choose_spec] at hh
    next => exact ⟨hD d hd,le_rfl⟩
  obtain ⟨D,hD⟩ := h ω grow scales
  have hp := hD (f D) (hf D).1
  have e : ∃ j, f j = f D := ⟨D,rfl⟩
  dsimp only [ω] at hp
  rw [dif_pos e] at hp
  have hn := (hf e.choose).2.2
  rw [e.choose_spec] at hn
  exact hn hp

end LinearArboricity.Cycles.Detach
