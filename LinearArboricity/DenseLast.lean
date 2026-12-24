import LinearArboricity.DenseAdvance

/-! Charges for the two final switches on the way to a meeting. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ : ℝ} {f : Frame U q n}
  {ω : Placement n} {P Q : Finset (Cell n)} {t u w b : ℕ} {s s' : Pivot n}
  {z z' : Label n} {l : Layer} {M : WalkMarks n} {r : Line n → ℕ}

def Meeting (P : Finset (Cell n)) (t : ℕ) (ω : Placement n) (l : Layer)
    (s s' : Pivot n) (z z' : Label n) : Prop :=
  s.row.1 ≠ z.1 ∧ s'.row.1 ≠ z'.1 ∧ z ∉ avoidSwitch P t s.ink.2 s.row ∧
    z' ∉ avoidSwitch P t s'.ink.2 s'.row ∧ arrive ω l s.ink z = arrive ω l s'.ink z'

def WalkMarks.close (M : WalkMarks n) (s s' : Pivot n) (z z' : Label n) :=
  M.add {s, s'} (s.extra z ∪ s'.extra z') ∅

theorem Capacity.close (h : Capacity M.all t u w) (hb : Balanced H f T I F m μ ω)
    (hs : 50 * (w + 2 * u) < m) (l : Layer) (hi : s.1 ≠ s'.1) :
    ∃ z z', Meeting M.all t ω l s s' z z' :=
  h.meet hb hs l (i := s.ink) (i' := s'.ink) hi s.row s'.row

omit [Fintype V] in
lemma Meeting.fresh (h : Meeting P t ω l s s' z z') :
    Disjoint (s.extra z ∪ s'.extra z') P :=
  disjoint_union_left.mpr ⟨five_fresh h.2.2.1, five_fresh h.2.2.2.1⟩

omit [Fintype V] in
lemma WalkMarks.Bounds.close (h : WalkMarks.Bounds Q t b r M)
    (hz : Meeting M.all t ω l s s' z z')
    (hk : s.2.2 ∈ Q ∪ M.next) (hk' : s'.2.2 ∈ Q ∪ M.next)
    (hs : s ∉ M.used) (hs' : s' ∉ M.used) :
    WalkMarks.Bounds Q t (b + 1) r (M.close s s' z z') := by
  apply h.add
  refine ⟨?_, empty_subset _, ?_, ?_, fun _ => le_rfl, ?_, ?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add (five_card _ _ _)
      (five_card _ _ _)).trans (by decide : 5 + 5 ≤ 11))
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hk
    · rwa [mem_singleton.mp hp]
  · simp [hs, hs']
  · intro k _ hh
    simp [HitsLine, slice] at hh
  · exact ((five_changes hz.2.2.1).imp (fun _ hh => Or.inl (used_pivot
      (mem_insert_self _ _) hh))).add ((five_changes hz.2.2.2.1).imp
      (fun _ hh => Or.inl (used_pivot (mem_insert_of_mem (mem_singleton_self _)) hh)))

end LinearArboricity.Dense.Template
