import LinearArboricity.DenseConnection

/-! A continuation may depart on any step of its current batch that
is incident with the layer it has reached. The switch consumes this
continuation and leaves all other pending strands available. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {n : ℕ} {u v : Cursor n} {s s' : Pivot n} {l : Layer} {d : Bool}
    {ω : Placement n} {M : WalkMarks n} {Q : Finset (Cell n)} {t b : ℕ}
    {r : Line n → ℕ} {z z' : Label n} {e : Exit n}

def Departs (u : Cursor n) (s : Pivot n) (d : Bool) (l : Layer) :=
  s.id = u.id ∧ s.layer d = u.layer ∧ s.layer (!d) = l

lemma Departs.ink (h : Departs u s d l) : s.ink = u.ink :=
  congrArg (fun x : StrandID n => (x.1, x.2.1)) h.1

lemma Departs.row (h : Departs u s d l) : s.row = u.row :=
  congrArg (fun x : StrandID n => x.2.2) h.1

lemma departure (u : Cursor n) {l : Layer} (h : Step u.ink.1 u.layer l) :
    ∃ s d, Departs u s d l := by
  obtain ⟨k, d, hk, hl⟩ := level_exists h
  refine ⟨(u.ink.1, k, u.ink.2, u.row), d, rfl, ?_, ?_⟩
  · exact (congrArg (order _) hk).trans ((order _).apply_symm_apply _)
  · exact (congrArg (order _) hl).trans ((order _).apply_symm_apply _)

lemma Pending.unused (hp : Pending M u) (ha : Departs u s d l) : s ∉ M.used :=
  fun hs => hp.2 _ hs ha.1

lemma Pending.known (hp : Pending M u) (ha : Departs u s d l) : s.2.2 ∈ Q ∪ M.next := by
  change s.id.2 ∈ Q ∪ M.next
  rw [ha.1]
  exact mem_union_right _ hp.1

lemma Pending.advance (h : Pending M v) (hs : s.id ≠ v.id)
    (ω : Placement n) (z : Label n) (E : Finset (Exit n)) :
    Pending (M.advance ω s z E) v := by
  refine ⟨mem_union_left _ h.1, ?_⟩
  intro p hp
  rcases mem_union.mp hp with he | he
  · exact h.2 _ he
  · rwa [mem_singleton.mp he]

lemma Pending.close (h : Pending M v) (hs : s.id ≠ v.id) (hs' : s'.id ≠ v.id)
    (z z' : Label n) : Pending (M.close s s' z z') v := by
  refine ⟨mem_union_left _ h.1, ?_⟩
  intro p hp
  rcases mem_union.mp hp with he | he
  · exact h.2 _ he
  rcases mem_insert.mp he with rfl | he
  · exact hs
  · rwa [mem_singleton.mp he]

variable [NeZero n]

lemma Continuing.ahead_mem {E : Finset (Exit n)} (h : Continuing M.all t ω s E z)
    (he : e ∈ E) : (resume ω s z e).id.2 ∉ M.all :=
  disjoint_left.mp h.fresh (mem_union_right _
    (ahead_subset ω s.ink z E (mem_image_of_mem _ he)))

omit [NeZero n] in
lemma Pending.fresh (h : Pending M v) (hm : WalkMarks.Bounds Q t b r M)
    (hu : u.id.2 ∉ M.all) : u.id ≠ v.id := by
  intro hh
  rw [hh] at hu
  exact hu (hm.kept h.1)

lemma Continuing.pending (h : Continuing M.all t ω s {e} z)
    (hm : WalkMarks.Bounds Q t b r M) (hk : s.2.2 ∈ Q ∪ M.next) :
    Pending (M.advance ω s z {e}) (resume ω s z e) := by
  refine ⟨mem_union_right _ (mem_image_of_mem _ (mem_singleton_self e)), ?_⟩
  intro p hp he
  have hh : p.id.2 ∈ Q ∪ M.next := by
    rcases mem_union.mp hp with hh | hh
    · exact hm.origin _ hh
    · rwa [mem_singleton.mp hh]
  rw [he] at hh
  exact h.ahead_mem (mem_singleton_self e) ((union_subset hm.init hm.kept) hh)

end LinearArboricity.Dense.Template
