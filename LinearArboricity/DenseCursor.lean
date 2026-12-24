import LinearArboricity.DenseOpeningAll

/-! A continuation records the layer reached and the strand kept for
the next step. Distinct active continuations have distinct strands. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

abbrev StrandID (n : ℕ) := Batch × Cell n

structure Cursor (n : ℕ) where
  layer : Layer
  ink : Ink n
  row : Label n

variable {V : Type u} {U : Finset V} {q m n : ℕ} {H : SimpleGraph V}
  {f : Frame U q n} {ω : Placement n} {P Q : Finset (Cell n)} {M : WalkMarks n}
  {s s' : Pivot n} {u v : Cursor n} {t : ℕ} {a : Label n}

def Cursor.id (u : Cursor n) : StrandID n := (u.ink.1, u.ink.2, u.row)
def Pivot.id (s : Pivot n) : StrandID n := (s.1, s.2.2)

noncomputable def Cursor.point (u : Cursor n) (ω : Placement n) := arrive ω u.layer u.ink u.row

def Pending (M : WalkMarks n) (u : Cursor n) : Prop :=
  u.id.2 ∈ M.next ∧ ∀ s ∈ M.used, s.id ≠ u.id

noncomputable def resume (ω : Placement n) (s : Pivot n) (a : Label n) (e : Exit n) :
    Cursor n := ⟨e.1, e.2, continueRow ω e.1 s.ink e.2 a⟩

lemma resume_point (ω : Placement n) (s : Pivot n) (a : Label n) (e : Exit n) :
    (resume ω s a e).point ω = arrive ω e.1 s.ink a :=
  continueRow_meet ω e.1 s.ink e.2 _

variable {S : Finset (Pivot n)} {Z : Pivot n → Finset (Exit n)} {z : Pivot n → Label n}
  {e e' : Exit n}

lemma resumed_mem (ω : Placement n) (z : Pivot n → Label n) (he : e ∈ Z s) :
    (resume ω s (z s) e).id.2 ∈ newly ω s (z s) (Z s) :=
  mem_union_right _ (ahead_subset ω s.ink (z s) (Z s) (mem_image_of_mem _ he))

lemma Begun.pending (h : Begun Q S t ω Z M z) (hq : ∀ s ∈ S, s.2.2 ∈ Q)
    (hs : s ∈ S) (he : e ∈ Z s) : Pending M (resume ω s (z s) e) := by
  refine ⟨h.kept s hs e he, ?_⟩
  intro u hu hi
  rw [h.used] at hu
  have hh : u.id.2 ∈ Q := hq u hu
  rw [hi] at hh
  exact disjoint_left.mp (h.fresh s hs) (resumed_mem ω z he) hh

lemma Begun.resume_ne (h : Begun Q S t ω Z M z) (hs : s ∈ S) (he : e ∈ Z s)
    (hs' : s' ∈ S) (he' : e' ∈ Z s') (hi : s = s' → e.2.1 ≠ e'.2.1) :
    (resume ω s (z s) e).id ≠ (resume ω s' (z s') e').id := by
  intro hh
  by_cases hn : s = s'
  · exact hi hn (congrArg (fun x : StrandID n => x.1) hh)
  have hc := resumed_mem ω z he
  rw [hh] at hc
  exact disjoint_left.mp (h.separate s hs s' hs' hn) hc (resumed_mem ω z he')

variable {E : Type*} {A : Finset E} {s : E → Pivot n} {d : E → Bool}
  {c : E → Change V q} {w : E → V} {out : E → Exit n}

lemma self_exit {a} (ha : a ∈ A) : out a ∈ launchExits A s out (s a) :=
  mem_image_of_mem _ (mem_filter.mpr ⟨ha, rfl⟩)

structure Active (M : WalkMarks n) (A : Finset E) (u : E → Cursor n) : Prop where
  pending : ∀ a ∈ A, Pending M (u a)
  different : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (u a).id ≠ (u b).id

lemma Launch.active (h : Launch A H f ω Q c w s d)
    (hy : Begun Q (initialPivots H f ω Q) t ω (launchExits A s out) M z)
    (ho : ∀ a ∈ A, (out a).2 = (f.placed ω).inks (c a).toColor) :
    Active M A (fun a => resume ω (s a) (z (s a)) (out a)) := by
  refine ⟨fun a ha => hy.pending (fun _ hs => (mem_initialPivots.mp hs).1)
    (h.initial a ha) (self_exit ha), ?_⟩
  intro a ha b hb hn
  refine hy.resume_ne (h.initial a ha) (self_exit ha) (h.initial b hb) (self_exit hb) ?_
  intro he
  rw [ho a ha, ho b hb]
  exact (h.separate a ha b hb hn he).2

end LinearArboricity.Dense.Template
