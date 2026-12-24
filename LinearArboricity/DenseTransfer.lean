import LinearArboricity.DenseBoard

/-! The degree effect of a cross edge directed along a walk. At the
arrival end its contribution cancels the next departure. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {f : Frame U q n} {ω : Placement n}
    {s : Pivot n} {d : Bool} {z : Label n} {i j : Ink n} {u : Cursor n}
    {Q P : Finset (Cell n)} {L : Finset (StrandID n)} {l : Layer}

noncomputable def inkPaint (f : Frame U q n) (ω : Placement n) (i : Ink n) :=
  f.paint ω i.1 i.2

noncomputable def Cursor.value (u : Cursor n) (f : Frame U q n) (ω : Placement n) :=
  f.place u.layer (u.point ω)

noncomputable def debt (f : Frame U q n) (ω : Placement n) (p : V → Fin q → ℤ)
    (u : Cursor n) (j : Ink n) :=
  p (u.value f ω) (inkPaint f ω j) - p (u.value f ω) (inkPaint f ω u.ink)

lemma Cursor.leads (h : Guarded Q P L u.id) :
    Leads f ω Q P L (u.value f ω) (inkPaint f ω u.ink) :=
  ⟨u.id, (order u.ink.1).symm u.layer, h, rfl, (place_arrive f ω u.layer u.ink u.row).symm⟩

lemma Departs.vertex (h : Departs u s d l) :
    s.vertex f ω d = u.value f ω := by
  rw [s.vertex_eq, h.ink, h.row, h.2.1]
  rfl

lemma Departs.paint (h : Departs u s d l) :
    s.paint f ω = inkPaint f ω u.ink := by rw [← h.ink]; rfl

lemma crossing (he : s.layer (!d) = l) (j : Ink n) (f : Frame U q n)
    (ω : Placement n) (z : Label n) :
    (s.other z).vertex f ω (!d) = (resume ω s z (l, j)).value f ω := by
  rw [Cursor.value, resume_point, Pivot.vertex_eq]
  change f.place (s.layer (!d)) (arrive ω (s.layer (!d)) s.ink z) =
    f.place l (arrive ω l s.ink z)
  rw [he]

lemma permit_arrival (he : s.layer (!d) = l) (hi : s.1 ≠ j.1)
    (h : Guarded Q P L (resume ω s z (l, j)).id) :
    Permitted f ω Q P L s z d (inkPaint f ω j) := by
  refine ⟨fun hh => hi (paint_inj hh).1.symm, ?_⟩
  rw [crossing he j]
  exact Cursor.leads (u := resume ω s z (l, j)) h

lemma transfer (ha : Departs u s d l) (j : Ink n) (f : Frame U q n) (ω : Placement n)
    (z : Label n) (p : V → Fin q → ℤ) :
    s.shift z f ω p d (inkPaint f ω j) =
      debt f ω p u j - debt f ω p (resume ω s z (l, j)) u.ink := by
  rw [Pivot.shift, ha.vertex, ha.paint, crossing ha.2.2 j]
  unfold debt
  change _ = _ - (_ - p _ (inkPaint f ω j))
  ring

noncomputable def divert (f : Frame U q n) (ω : Placement n) (s : Pivot n)
    (d : Bool) (j : Ink n) (e : Bool) :=
  if e = d then inkPaint f ω j else s.paint f ω

lemma divert_permitted (ha : Permitted f ω Q P L s z d (inkPaint f ω j))
    (hm : Guarded Q P L (s.other z).id) (e : Bool) :
    Permitted f ω Q P L s z e (divert f ω s d j e) := by
  unfold divert
  split
  · subst e
    exact ha
  · exact permitted_self hm e

lemma divert_effect (h : s.row.1 ≠ z.1) (ha : Departs u s d l) (j : Ink n)
    (p : V → Fin q → ℤ) :
    (s.swap z f ω (divert f ω s d j)).effect f ω p =
      debt f ω p u j - debt f ω p (resume ω s z (l, j)) u.ink := by
  rw [Pivot.swap_effect h, ← transfer ha j]
  cases d <;> simp [divert, Pivot.shift_self]

end LinearArboricity.Dense.Template
