import LinearArboricity.DenseEffect

/-! Orienting a finite family of paired incidences. At each end of an
edge, turn to its partner at that vertex. The two orientations of a
single edge belong to disjoint orbits of this rule. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

abbrev Dart (E : Type*) := E × Bool

variable {E : Type*}

def reverse (d : Dart E) : Dart E := (d.1, !d.2)

@[simp] lemma reverse_reverse (d : Dart E) : reverse (reverse d) = d := by
  simp [reverse]

lemma reverse_ne (d : Dart E) : reverse d ≠ d := by
  obtain ⟨e, b⟩ := d
  simp [reverse]

structure Turns (E : Type*) where
  turn : Dart E → Dart E
  twice : Function.Involutive turn
  moves : ∀ d, turn d ≠ d

namespace Turns

variable (T : Turns E)

def advance (d : Dart E) := T.turn (reverse d)

lemma injective : Function.Injective T.advance :=
  T.twice.injective.comp (Function.Involutive.injective reverse_reverse)

lemma backward (d : Dart E) : T.advance (reverse (T.advance d)) = reverse d := by
  rw [advance, reverse_reverse, advance, T.twice]

lemma separate (d : Dart E) (k : ℕ) : (T.advance^[k]) d ≠ reverse d := by
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
    match k with
    | 0 => exact (reverse_ne d).symm
    | 1 => exact T.moves (reverse d)
    | k + 2 =>
      intro he
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at he
      exact ih k (by omega) (T.advance d)
        (T.injective (he.trans (T.backward d).symm))

variable [Fintype E]

noncomputable def orbit (d : Dart E) := univ.filter fun e => ∃ k : ℕ, (T.advance^[k]) d = e

lemma orbit_step (d : Dart E) : T.orbit (T.advance d) = T.orbit d := by
  have he : T.orbit (T.advance d) = (T.orbit d).image T.advance := by
    ext e
    simp only [orbit, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k, rfl⟩, (Function.iterate_succ_apply' _ _ _).symm.trans
        (Function.iterate_succ_apply _ _ _)⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, (Function.iterate_succ_apply _ _ _).symm.trans
        (Function.iterate_succ_apply' _ _ _)⟩
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨k, hk⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, k + 1, (Function.iterate_succ_apply _ _ _).trans hk⟩
  · rw [he, card_image_of_injective _ T.injective]

noncomputable def rank (d : Dart E) : ℕ := (Fintype.equivFin _ (T.orbit d)).val

lemma rank_ne (d : Dart E) : T.rank d ≠ T.rank (reverse d) := by
  intro he
  have ho : T.orbit d = T.orbit (reverse d) :=
    (Fintype.equivFin _).injective (Fin.ext he)
  have hm : reverse d ∈ T.orbit d := by
    rw [ho]
    exact mem_filter.mpr ⟨mem_univ _, 0, rfl⟩
  obtain ⟨k, hk⟩ := (mem_filter.mp hm).2
  exact T.separate d k hk

noncomputable def pick (e : E) : Dart E :=
  if T.rank (e, false) < T.rank (e, true) then (e, false) else (e, true)

@[simp] lemma pick_first (e : E) : (T.pick e).1 = e := by unfold pick; split <;> rfl

lemma rank_pick (e : E) : T.rank (T.pick e) < T.rank (reverse (T.pick e)) := by
  unfold pick
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt ‹_›) (T.rank_ne (e, true))

lemma picked (d : Dart E) (h : T.rank d < T.rank (reverse d)) : T.pick d.1 = d := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact if_pos h
  · exact if_neg h.asymm

lemma next_pick (e : E) : T.pick (T.advance (T.pick e)).1 = T.advance (T.pick e) := by
  apply T.picked
  have h := T.rank_pick e
  have hh := T.orbit_step (reverse (T.advance (T.pick e)))
  rw [T.backward] at hh
  unfold rank
  rw [T.orbit_step, ← hh]
  exact h

noncomputable def next (T : Turns E) : Equiv.Perm E := by
  let f := fun e => (T.advance (T.pick e)).1
  have hf : Function.Injective f := by
    intro e e' h
    have hh := congrArg T.pick h
    unfold f at hh
    rw [T.next_pick, T.next_pick] at hh
    simpa only [pick_first] using congrArg Prod.fst (T.injective hh)
  exact Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩

lemma advance_next (e : E) : T.pick (T.next e) = T.advance (T.pick e) := T.next_pick e

end Turns

end LinearArboricity.Dense.Template
