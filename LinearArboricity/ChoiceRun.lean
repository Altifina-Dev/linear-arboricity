import LinearArboricity.ChoiceMargins
import LinearArboricity.ChoiceNeighbours
import LinearArboricity.ChoiceOutcome

/-! Simultaneous success of all the tests in a matching round. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cycles.Nibble

open Sampling LocalLemma

universe u

variable {W J Z I : Type u} [Fintype W] [Fintype Z] [Fintype I] {E : J → Finset W} {A : Finset J}
    {k : ℕ} {F : Z → Finset W} {link : J ↪ Z} {h d ε : ℝ} {C : I → Finset W} {m : I → ℝ}

noncomputable def observable (E : J → Finset W) (F : Z → Finset W) (link : J ↪ Z)
    (A : Finset J) (C : I → Finset W) (i : Test W I) : (Z → Bool) → ℝ :=
  match i with
  | .inl x => estimate E F A x
  | .inr p => tests (C p.1) (check E F link A p.2)

noncomputable def sensitivity (i : Test W I) : ℝ :=
  match i with
  | .inl _ => 6
  | .inr _ => 12

noncomputable def tilt (h : ℝ) (k : ℕ) (i : Test W I) : ℝ :=
  match i with
  | .inl _ => degreeT h
  | .inr _ => controlT h k

noncomputable def errorBound (h d : ℝ) (k : ℕ) (C : I → Finset W) (m : I → ℝ)
    (i : Test W I) : ℝ :=
  match i with
  | .inl _ => d / (2 * h^6)
  | .inr p => tolerance h k (C p.1).card (m p.1)

theorem Trials.run (t : Trials E A k F link) (s : Setup E A C m h d)
    (a : Rates h d ε k) : ∃ z, Successful E F link A C m h d k z := by
  let f := observable E F link A C
  have hr (i : Test W I) : Reads (f i) (reads F C i) := by
    cases i with
    | inl x => exact t.estimate_reads x
    | inr p => exact t.check_reads _ _
  have hc (i : Test W I) : Changes (f i) (reads F C i) (fun _ ↦ sensitivity i) := by
    cases i with
    | inl x => exact t.estimate_changes s.pair x
    | inr p => exact t.check_changes _ _
  have ht (i : Test W I) : 0 ≤ tilt h k i ∧ tilt h k i * sensitivity i ≤ 1 := by
    cases i with
    | inl x => exact a.degree_t
    | inr p => exact a.control_t
  have hu (i : Test W I) : h^2 + tilt h k i ^ 2 *
      ((∑ _j ∈ reads F C i, mark h k) * sensitivity i ^ 2) ≤
        tilt h k i * errorBound h d k C m i := by
    rw [sum_const, nsmul_eq_mul]
    cases i with
    | inl x =>
      exact a.degree_tail (N := (vicinity F x).card) (by exact_mod_cast t.near x)
    | inr p =>
      refine a.control_tail (N := (localSet F (C p.1)).card) ?_ (s.scale p.1) (s.nonneg _) ?_
      · exact_mod_cast t.near_set (C p.1)
      · intro hb
        exact s.large _ (card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hb)))
  have hb : mean (coin (mark h k))
      (fun b ↦ @ite ℝ (b = false) (Classical.propDecidable _) 0 1) ≤ mark h k := by
    have he : (fun b : Bool ↦ @ite ℝ (b = false) (Classical.propDecidable _) 0 1) =
        (fun b : Bool ↦ if b = false then (0 : ℝ) else 1) := by
      funext b
      cases b <;> simp
    rw [he]
    exact (coin_baseline _).le
  obtain ⟨z, hz⟩ := concentrate (a := fun _ ↦ false) (p := fun _ ↦ coin (mark h k))
    (q := fun _ ↦ mark h k) (fun _ ↦ coin_pos a.mark_low (Rates.mark_high _ _))
    (fun _ ↦ coin_sum _) (fun _ ↦ hb) (by linarith only [a.large] : 100 ≤ h)
    f (reads F C) sensitivity (tilt h k) (errorBound h d k C m)
    hr hc (t.read_size s a) (t.read_overlap s a) ht hu
  refine ⟨z, fun x ↦ hz (.inl x), ?_⟩
  intro i b hi
  have hh := hz (.inr (i,b))
  have he : ((C i).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hi).ne'
  simp only [errorBound, tolerance, if_neg he] at hh
  exact hh

theorem one_round : OneRound.{u} := by
  refine ⟨10000000000, ?_⟩
  intro h d ε hh hd hd' he he' W J I fW fJ fI E A C m s b
  let k := ⌈(1 + ε) * d⌉₊
  have hp : 0 ≤ d := (pow_nonneg (by linarith : 0 ≤ h) _).trans hd
  have a : Rates h d ε k :=
    ⟨hh, hd, hd', he, he', Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have t := s.trials (k := k) (fun x ↦ Nat.cast_le.mp ((b.upper x).trans a.round_up))
  obtain ⟨z, hz⟩ := t.run s a
  exact ⟨_, _, hz.round t s a b⟩

end LinearArboricity.Cycles.Nibble
