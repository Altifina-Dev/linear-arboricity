import LinearArboricity.DenseTransfer

/-! Adding one ordinary continuation to a partially colored graph. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {s : Pivot n} {d : Bool} {z : Label n}
    {j : Ink n} {u : Cursor n} {Q P R : Finset (Cell n)} {l : Layer}
    {B : Board q n} {G : Grant n} {M : WalkMarks n} {t : ℕ}

lemma Board.Ready.prepare (h : B.Ready Q P u.id) (hb : B.Valid H f ω Q P)
    (ha : Available H f ω Q) (hg : G.Valid R) (hd : Disjoint R P)
    (hs : Departs u s d l) (hz : s.row.1 ≠ z.1)
    (hsub : s.extra z ⊆ R) (hu : (s.grant z).use ⊆ G.use)
    (hm : (s.other z).id ∈ G.guard) (hi : u.ink.1 ≠ j.1)
    (hr : (resume ω s z (l, j)).id ∈ G.guard) :
    let Y := s.swap z f ω (divert f ω s d j)
    Certified H f ω Q (P ∪ R) (B.used ∪ G.use) Y ∧ Compatible Q B.patch Y := by
  have hh : s.1 ≠ j.1 := by change s.ink.1 ≠ _; rwa [hs.ink]
  have h' : B.Ready Q P s.id := by rwa [hs.1]
  have hv := hg.new hb.cert.tracked hb.subset hd hr
  have he := hg.new hb.cert.tracked hb.subset hd hm
  exact ⟨Pivot.certified ha (hg.track hb.cert.tracked hb.subset hd)
    (ha _ (mem_sdiff.mp (h'.marked hb)).2) (Or.inr (mem_union_left _ h'.1.1))
    hz (hu.trans subset_union_right) (divert_permitted (permit_arrival hs.2.2 hh hv) he),
    Compatible.square hz hb.cert hb.subset (hd.mono_left hsub) (Or.inr h'.2)⟩

lemma Board.Ready.keep {v : Cursor n} (h : B.Ready Q P v.id) (hb : B.Valid H f ω Q P)
    (hd : Disjoint (s.extra z) P) (hs : Departs u s d l) (hz : s.row.1 ≠ z.1)
    (hn : u.id ≠ v.id) (g : Bool → Fin q) : Untouched (s.swap z f ω g) v.id :=
  Untouched.square hz (by rwa [hs.1]) (disjoint_right.mp hd (mem_sdiff.mp (h.marked hb)).1)

lemma diverse_one (hs : Departs u s d l) (hi : u.ink.1 ≠ j.1) :
    Diverse s {(l, j)} := by
  have hh : s.1 ≠ j.1 := by change s.ink.1 ≠ _; rwa [hs.ink]
  simp [Diverse, hh]

variable [NeZero n]

theorem Board.Ready.advance (h : B.Ready Q M.all u.id) (hb : B.Valid H f ω Q M.all)
    (ha : Available H f ω Q) (hs : Departs u s d l) (hi : u.ink.1 ≠ j.1)
    (hz : Continuing M.all t ω s {(l, j)} z) :
    let w := resume ω s z (l, j)
    let N := M.advance ω s z {(l, j)}
    ∃ B' : Board q n, B'.Valid H f ω Q N.all ∧ B.patch.domain ⊆ B'.patch.domain ∧
      B'.Ready Q N.all w.id ∧
      (∀ v : Cursor n, B.Ready Q M.all v.id → u.id ≠ v.id → B'.Ready Q N.all v.id ∧
        w.id ≠ v.id) ∧
      ∀ p : V → Fin q → ℤ, B'.patch.effect f ω p =
        B.patch.effect f ω p + (debt f ω p u j - debt f ω p w u.ink) := by
  let G := advanceGrant ω s z {(l, j)}
  let Y := s.swap z f ω (divert f ω s d j)
  let w := resume ω s z (l, j)
  have hg := (diverse_one hs hi).valid hz.1 ω
  have hr : w.id ∈ G.guard := mem_union_right _ (mem_image_of_mem _ (mem_singleton_self _))
  have hm : (s.other z).id ∈ G.guard := mem_union_left _ (mem_singleton_self _)
  have hd := hz.fresh
  obtain ⟨hy, hc⟩ := h.prepare hb ha hg hd hs hz.1 subset_union_left subset_union_left hm hi hr
  have hh : s.1 ≠ j.1 := by change s.ink.1 ≠ _; rwa [hs.ink]
  have hu : Untouched Y w.id := by
    intro x hx he
    have hh' : x.id.1 = w.id.1 := congrArg Prod.fst he
    rcases Pivot.square_mem hz.1 hx with rfl | ⟨hx', _⟩
    · exact hh hh'
    · exact hh (hx'.symm.trans hh')
  refine ⟨B.add G Y, hb.add hg hd hy hc, subset_union_left, hb.ready hg hd hr hu, ?_, ?_⟩
  · intro v hv hn
    refine ⟨hv.add hg hd (hv.keep hb (hd.mono_left subset_union_left) hs hz.1 hn _), ?_⟩
    intro he
    have hh' : w.id.2 ∈ M.all := he.symm ▸ (mem_sdiff.mp (hv.marked hb)).1
    exact disjoint_left.mp hd (hg.inside _ (hg.uses hr)) hh'
  · intro p
    exact (Patch.effect_add hc.disjoint p).trans
      (congrArg (B.patch.effect f ω p + ·) (divert_effect hz.1 hs j p))

end LinearArboricity.Dense.Template
