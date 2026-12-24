import LinearArboricity.DensePush

/-! The two cross edges at a meeting receive opposite transfers at the
same vertex. Their remaining degrees there cancel. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {s s' : Pivot n} {d d' : Bool} {z z' : Label n}
    {j : Ink n} {u v : Cursor n} {Q P R : Finset (Cell n)} {l : Layer}
    {B : Board q n} {X Y Z : Patch q n} {M : WalkMarks n} {t : ℕ}

lemma Compatible.join (h : Compatible Q X Y) (h' : Compatible Q X Z) :
    Compatible Q X (Y.add Z) := by
  intro a ha b hb
  exact (mem_union.mp hb).elim (h _ ha b) (h' _ ha b)

lemma Compatible.different {g g' : Bool → Fin q}
    (h : s.row.1 ≠ z.1) (h' : s'.row.1 ≠ z'.1) (hn : s.1 ≠ s'.1) :
    Compatible Q (s.swap z f ω g) (s'.swap z' f ω g') := by
  intro a ha b hb he
  have hh : a.1 = b.1 := congrArg (fun x : StrandID n => x.1) he
  have h₁ : a.1 = s.1 := (Pivot.square_mem h ha).elim (fun h => h ▸ rfl) And.left
  have h₂ : b.1 = s'.1 := (Pivot.square_mem h' hb).elim (fun h => h ▸ rfl) And.left
  exact False.elim (hn (h₁.symm.trans (hh.trans h₂)))

lemma meeting_id (hs' : Departs v s' d' l)
    (he : arrive ω l s.ink z = arrive ω l s'.ink z') :
    (resume ω s z (l, v.ink)).id = (s'.other z').id := by
  rw [← hs'.ink]
  change (s'.ink.1, s'.ink.2, atRow ω l s'.ink (arrive ω l s.ink z)) = _
  rw [he, atRow_arrive]
  rfl

lemma meeting_cancel (he : arrive ω l s.ink z = arrive ω l s'.ink z')
    (u v : Cursor n) (p : V → Fin q → ℤ) :
    debt f ω p (resume ω s z (l, v.ink)) u.ink +
      debt f ω p (resume ω s' z' (l, u.ink)) v.ink = 0 := by
  unfold debt Cursor.value
  rw [resume_point, resume_point, he]
  change (p (f.place l _) (inkPaint f ω u.ink) - p (f.place l _) (inkPaint f ω v.ink)) +
    (p (f.place l _) (inkPaint f ω v.ink) - p (f.place l _) (inkPaint f ω u.ink)) = 0
  ring

variable [NeZero n]

theorem Board.Ready.close (hu : B.Ready Q M.all u.id) (hv : B.Ready Q M.all v.id)
    (hb : B.Valid H f ω Q M.all) (ha : Available H f ω Q) (hs : Departs u s d l)
    (hs' : Departs v s' d' l) (hi : u.ink.1 ≠ v.ink.1)
    (hz : Meeting M.all t ω l s s' z z') :
    let N := M.close s s' z z'
    ∃ B' : Board q n, B'.Valid H f ω Q N.all ∧ B.patch.domain ⊆ B'.patch.domain ∧
      (∀ w : Cursor n, B.Ready Q M.all w.id → u.id ≠ w.id → v.id ≠ w.id → B'.Ready Q N.all w.id) ∧
      ∀ p : V → Fin q → ℤ, B'.patch.effect f ω p =
        B.patch.effect f ω p + (debt f ω p u v.ink + debt f ω p v u.ink) := by
  let G := (s.grant z).add (s'.grant z')
  let Y := s.swap z f ω (divert f ω s d v.ink)
  let Z := s'.swap z' f ω (divert f ω s' d' u.ink)
  have hn : s.1 ≠ s'.1 := by change s.ink.1 ≠ s'.ink.1; rwa [hs.ink, hs'.ink]
  have hg := meeting_valid hz.1 hz.2.1 hn
  have hd := hz.fresh
  have hm : (s.other z).id ∈ G.guard := mem_union_left _ (mem_singleton_self _)
  have hm' : (s'.other z').id ∈ G.guard := mem_union_right _ (mem_singleton_self _)
  have he := hz.2.2.2.2
  obtain ⟨hy, hc⟩ := hu.prepare hb ha hg hd hs hz.1 subset_union_left subset_union_left
    hm hi (by rw [meeting_id hs' he]; exact hm')
  obtain ⟨hz', hc'⟩ := hv.prepare hb ha hg hd hs' hz.2.1 subset_union_right subset_union_right
    hm' hi.symm (by rw [meeting_id hs he.symm]; exact hm)
  have hYZ : Compatible Q Y Z := Compatible.different hz.1 hz.2.1 hn
  have hX := hc.join hc'
  refine ⟨B.add G (Y.add Z), hb.add hg hd (hy.add hz' hYZ) hX, subset_union_left, ?_, ?_⟩
  · intro w hw h₁ h₂
    exact hw.add hg hd ((hw.keep hb (hd.mono_left subset_union_left) hs hz.1 h₁ _).add
      (hw.keep hb (hd.mono_left subset_union_right) hs' hz.2.1 h₂ _))
  · intro p
    have hh := meeting_cancel (f := f) he u v p
    refine (Patch.effect_add hX.disjoint p).trans (congrArg (B.patch.effect f ω p + ·) ?_)
    rw [Patch.effect_add hYZ.disjoint, divert_effect hz.1 hs, divert_effect hz.2.1 hs']
    linarith only [hh]

end LinearArboricity.Dense.Template
