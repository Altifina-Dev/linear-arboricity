import LinearArboricity.DenseOrientation

/-! Arrange the requests in cyclic order. Each orbit of the permutation
gives a closed trail of distinct requests. A color can occur more than
once, since the polygon vertices used next are indexed by requests. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {E C : Type*} {s t : E → C}

def endpoint (s t : E → C) (d : Dart E) := if d.2 then t d.1 else s d.1

noncomputable def selectEnd (t : E → C) (c : C) (e : E) : Dart E := (e, decide (t e = c))

lemma endpoint_mem (s t : E → C) (d : Dart E) :
    s d.1 = endpoint s t d ∨ t d.1 = endpoint s t d := by
  unfold endpoint
  split
  · exact .inr rfl
  · exact .inl rfl

lemma selectEnd_endpoint (h : ∀ e, s e ≠ t e) (d : Dart E) :
    selectEnd t (endpoint s t d) d.1 = d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [selectEnd, endpoint, (h e).symm]

lemma endpoint_selectEnd {c : C} {e : E} (h : s e = c ∨ t e = c) :
    endpoint s t (selectEnd t c e) = c := by
  by_cases hh : t e = c
  · simp [endpoint, selectEnd, hh]
  · simp [endpoint, selectEnd, hh, h.resolve_right hh]

structure CycleForm (s t : E → C) where
  next : Equiv.Perm E
  color : E → C
  moved : ∀ e, next e ≠ e
  covers : ∀ e, (color e = s e ∧ color (next e) = t e) ∨
    (color e = t e ∧ color (next e) = s e)

variable [Fintype E] [DecidableEq C]

lemma paired_turns (hne : ∀ e, s e ≠ t e)
    (he : ∀ c, (univ.filter fun e => s e = c ∨ t e = c).card % 2 = 0) :
    ∃ T : Turns E, ∀ d, endpoint s t (T.turn d) = endpoint s t d := by
  let D := fun c => univ.filter fun e => s e = c ∨ t e = c
  have hp (c) : ∃ p, PairsOn (D c) p := by
    obtain ⟨p, hp, _⟩ := pair_safely (D c) (fun _ _ => False) (he c)
      (by simp) (by simp) (by simp)
      (fun hh => by obtain ⟨x, hx⟩ := hh; exact ⟨x, hx, by simp⟩)
    exact ⟨p, hp⟩
  choose p hp using hp
  let f := fun d : Dart E =>
    selectEnd t (endpoint s t d) (p (endpoint s t d) d.1)
  have hd (d : Dart E) : d.1 ∈ D (endpoint s t d) :=
    mem_filter.mpr ⟨mem_univ _, endpoint_mem s t d⟩
  have heq (d) : endpoint s t (f d) = endpoint s t d :=
    endpoint_selectEnd (mem_filter.mp (hp _ _ (hd d)).1).2
  refine ⟨⟨f, ?_, ?_⟩, heq⟩
  · intro d
    change selectEnd t (endpoint s t (f d)) (p (endpoint s t (f d)) (p (endpoint s t d) d.1))
      = d
    rw [heq, (hp _ _ (hd d)).2.2, selectEnd_endpoint hne]
  · intro d h
    exact (hp _ _ (hd d)).2.1 (congrArg Prod.fst h)

theorem cycle_form (hne : ∀ e, s e ≠ t e)
    (he : ∀ c, (univ.filter fun e => s e = c ∨ t e = c).card % 2 = 0) :
    Nonempty (CycleForm s t) := by
  obtain ⟨T, hT⟩ := paired_turns hne he
  let c := fun e => endpoint s t (T.pick e)
  have hc (e) : c (T.next e) = endpoint s t (reverse (T.pick e)) := by
    unfold c
    rw [T.advance_next, Turns.advance, hT]
  have hh (e) : (c e = s e ∧ c (T.next e) = t e) ∨ (c e = t e ∧ c (T.next e) = s e) := by
    rw [hc]
    unfold c
    cases hb : (T.pick e).2 <;> simp [endpoint, reverse, hb]
  refine ⟨⟨T.next, c, ?_, hh⟩⟩
  intro e h
  have hf := hh e
  rw [h] at hf
  rcases hf with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hne _ (ha.symm.trans hb)
  · exact hne _ (hb.symm.trans ha)

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ}
    {L : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {μ δ : ℝ}

theorem Bounded.cycles (h : Bounded f B m μ δ) : Nonempty (CycleForm source B.dest) :=
  cycle_form B.distinct (fun i => (h.at_color i).1)

end LinearArboricity.Dense.Template
