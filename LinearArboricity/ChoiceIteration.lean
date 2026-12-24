import LinearArboricity.ChoiceRound
import LinearArboricity.ChoiceTimes

/-! A matching meeting all control bounds, conditional on one round. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cycles.Nibble

universe u

variable {W J I : Type u} [Fintype W] [Fintype J] [Fintype I]

def Matching : Prop :=
  ∃ H : ℝ, ∀ h d : ℝ, H ≤ h → h^20 ≤ d → d ≤ exp h →
    ∀ (W J I : Type u) [Fintype W] [Fintype J] [Fintype I]
      (E : J → Finset W) (A : Finset J) (C : I → Finset W) (m : I → ℝ),
      Setup E A C m h d → Bounds E A C d (1 / h^6) →
        ∃ P ⊆ A, Matched E P ∧ ∀ i, ((C i \ P.biUnion E).card : ℝ) ≤ 2 * m i / h

theorem matching_of_one_round (input : OneRound.{u}) : Matching.{u} := by
  obtain ⟨H, run⟩ := input
  refine ⟨max H (max 10000000000 (exp 1)), ?_⟩
  intro h d hh hd hd' W J I fW fJ fI E A C m a b
  obtain ⟨hH, h₁, h₂⟩ := (max_le_iff.mp hh).imp_right max_le_iff.mp
  have hp : 0 < h := by linarith
  obtain ⟨s, t⟩ := schedule h₁ h₂ hd hd'
  have go (k j : ℕ) (hj : j + k ≤ s) (A : Finset J) (C : I → Finset W)
      (a : Setup E A C m h (target h d j)) (b : Bounds E A C (target h d j) (slack h j)) :
      ∃ P ⊆ A, Matched E P ∧ ∀ i, ((C i \ P.biUnion E).card : ℝ) ≤
        survival h k * (C i).card + 42 * k * m i / h^4 := by
    induction k generalizing j A C with
    | zero =>
      refine ⟨∅, empty_subset _, ?_, ?_⟩
      · simp [Matched]
      · simp [survival]
    | succ k ih =>
      have hjs : j ≤ s := by omega
      obtain ⟨P, D, r⟩ := run h _ _ hH (t.lower j hjs) (t.upper j hjs)
        (by unfold slack; positivity) (t.precision j hjs) W J I _ _ _ _ a b
      have ha := a.restrict D ((by positivity : 0 ≤ h^13).trans (t.lower j hjs))
      have hb := r.degree
      rw [← target_succ] at ha hb
      rw [← slack_succ] at hb
      obtain ⟨Q, hQ, hq, hu⟩ := ih (j + 1) (by omega) _ _ ha hb
      refine ⟨P ∪ Q, (r.join hQ hq).1, (r.join hQ hq).2, fun i ↦ ?_⟩
      refine le_trans (r.missed Q i) ?_
      have hv : 0 ≤ survival h k := (exp_pos _).le
      have hc := mul_le_mul_of_nonneg_left (r.survive i) hv
      have hm := mul_le_of_le_one_left
        (div_nonneg (a.nonneg i) (by positivity : 0 ≤ h^4)) (survival_le h k)
      rw [survival_succ, Nat.cast_add, Nat.cast_one]
      have hu' := hu i
      simp only [div_eq_mul_inv] at hu' hc hm ⊢
      linarith only [hu', hc, hm]
  have ha : Setup E A C m h (target h d 0) := by simpa [target] using a
  have hb : Bounds E A C (target h d 0) (slack h 0) := by simpa [target, slack] using b
  obtain ⟨P, hP, hp', hu⟩ := go s 0 (by omega) A C ha hb
  refine ⟨P, hP, hp', fun i ↦ le_trans (hu i) ?_⟩
  have h₃ := mul_le_mul_of_nonneg_left (a.scale i) (show 0 ≤ survival h s from (exp_pos _).le)
  have h₄ := mul_le_mul_of_nonneg_right t.total (a.nonneg i)
  simp only [div_eq_mul_inv] at h₄ ⊢
  linarith only [h₃, h₄]

end LinearArboricity.Cycles.Nibble
