import LinearArboricity.DenseLedger

/-! Charges for starting and continuing walks. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

abbrev Exit (n : ℕ) := Layer × Ink n

variable {n : ℕ} {P Q : Finset (Cell n)} {t b d u w : ℕ}
    {ω : Placement n} {i : Ink n} {E : Finset (Exit n)} {z : Label n} {l : Line n}
    {M : WalkMarks n} {r r' : Line n → ℕ} {s : Pivot n}

def Pivot.ink (s : Pivot n) : Ink n := (s.1, s.2.2.1)

def Pivot.row (s : Pivot n) : Label n := s.2.2.2

def Pivot.extra (s : Pivot n) (z : Label n) : Finset (Cell n) := five s.ink.2 s.row z

noncomputable def ahead (ω : Placement n) (i : Ink n) (z : Label n) (e : Exit n) : Cell n :=
  (e.2.2, continueRow ω e.1 i e.2 z)

noncomputable def exitMarks (ω : Placement n) (i : Ink n) (z : Label n) (E : Finset (Exit n)) :=
  E.biUnion fun e => three e.2.2 (continueRow ω e.1 i e.2 z)

noncomputable def newly (ω : Placement n) (s : Pivot n) (z : Label n) (E : Finset (Exit n)) :=
  s.extra z ∪ exitMarks ω s.ink z E

noncomputable def WalkMarks.advance (M : WalkMarks n) (ω : Placement n)
    (s : Pivot n) (z : Label n) (E : Finset (Exit n)) :=
  M.add {s} (newly ω s z E) (E.image (ahead ω s.ink z))

lemma ahead_subset (ω : Placement n) (i : Ink n) (z : Label n) (E : Finset (Exit n)) :
    E.image (ahead ω i z) ⊆ exitMarks ω i z E := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  exact mem_biUnion.mpr ⟨e, he, mem_insert_self _ _⟩

lemma exitMarks_card (ω : Placement n) (i : Ink n) (z : Label n) (E : Finset (Exit n)) :
    (exitMarks ω i z E).card ≤ E.card * 3 := by
  refine card_biUnion_le.trans ((sum_le_sum (s := E) (fun e _ => three_card e.2.2
    (continueRow ω e.1 i e.2 z))).trans ?_)
  rw [sum_const, smul_eq_mul]

lemma newly_card (ω : Placement n) (s : Pivot n) (z : Label n) (he : E.card ≤ 2) :
    (newly ω s z E).card ≤ 11 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add (five_card _ _ _)
    (exitMarks_card ω s.ink z E)).trans ?_)
  omega

lemma used_pivot {S : Finset (Pivot n)} (hs : s ∈ S) (hl : read l.1 s.2.2 = l.2) :
    (pivotsOn S l).Nonempty := ⟨s, mem_filter.mpr ⟨hs, hl⟩⟩

variable [NeZero n]

def Continuing (P : Finset (Cell n)) (t : ℕ) (ω : Placement n) (s : Pivot n)
    (E : Finset (Exit n)) (z : Label n) : Prop :=
  s.row.1 ≠ z.1 ∧ z ∉ avoidSwitch P t s.ink.2 s.row ∧
    ∀ e ∈ E, continueRow ω e.1 s.ink e.2 z ∉ avoidThree P t e.2.2

lemma Continuing.fresh (h : Continuing P t ω s E z) : Disjoint (newly ω s z E) P := by
  rw [disjoint_left]
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact disjoint_left.mp (five_fresh h.2.1) hx
  obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (three_fresh (h.2.2 e he)) hx

lemma Continuing.cost (h : Continuing P t ω s E z)
    (hr : ∀ e ∈ E, r (none, e.2.2) < r' (none, e.2.2)) :
    Changes P (exitMarks ω s.ink z E) t (fun l => r l < r' l) := by
  intro l ht hl
  obtain ⟨x, hx, he⟩ := hl.witness
  obtain ⟨e, he', ha⟩ := mem_biUnion.mp hx
  rw [← three_changes (h.2.2 e he') l ht (hitsLine_of ha he)]
  exact hr e he'

lemma WalkMarks.Bounds.advance (h : WalkMarks.Bounds Q t b r M)
    (hz : Continuing M.all t ω s E z) (he : E.card ≤ 2) (hk : s.2.2 ∈ Q ∪ M.next)
    (hs : s ∉ M.used) (hm : ∀ l, r l ≤ r' l)
    (hr : ∀ e ∈ E, r (none, e.2.2) < r' (none, e.2.2)) :
    WalkMarks.Bounds Q t (b + 1) r' (M.advance ω s z E) := by
  apply h.add
  have hc := hz.cost hr
  refine ⟨newly_card ω s z he, (ahead_subset _ _ _ _).trans subset_union_right,
    ?_, disjoint_singleton_left.mpr hs, hm, ?_, ?_⟩
  · intro s' hs'
    rwa [mem_singleton.mp hs']
  · exact fun l ht hl => hc l ht (hl.mono (ahead_subset _ _ _ _))
  · exact ((five_changes hz.2.1).imp (fun _ hh => Or.inl (used_pivot
      (mem_singleton_self _) hh))).add (hc.imp (fun _ => Or.inr))

theorem Capacity.advance (h : Capacity M.all t u w) (hs : 11 * (w + 2 * u) < n)
    (ω : Placement n) (s : Pivot n) (he : E.card ≤ 2) :
    ∃ z, Continuing M.all t ω s E z := h.choose hs ω s.ink s.row E he

end LinearArboricity.Dense.Template
