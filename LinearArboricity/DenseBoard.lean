import LinearArboricity.DenseSquareCert

/-! Composition rules for switches. A free continuation is a guarded
strand that has not yet been changed on any step. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {g : Bool → Fin q} {s : Pivot n}
    {Q P R : Finset (Cell n)} {X Y : Patch q n} {z : Label n}
    {L : Finset (StrandID n)} {a : StrandID n} {G : Grant n}

def Untouched (X : Patch q n) (a : StrandID n) := ∀ t ∈ X.domain, t.id ≠ a

lemma Untouched.add (hx : Untouched X a) (hy : Untouched Y a) : Untouched (X.add Y) a :=
  fun t ht => (mem_union.mp ht).elim (hx t) (hy t)

lemma Untouched.square (h : s.row.1 ≠ z.1) (hs : s.id ≠ a)
    (he : a.2 ∉ s.extra z) : Untouched (s.swap z f ω g) a := by
  intro t ht hi
  rcases Pivot.square_mem h ht with rfl | ⟨_, hh⟩
  · exact hs hi
  change t.id.2 ∈ _ at hh
  rw [hi] at hh
  exact he hh

lemma Compatible.square (h : s.row.1 ≠ z.1) (hc : Certified H f ω Q P L X)
    (hq : Q ⊆ P) (he : Disjoint (s.extra z) P)
    (hs : (s.2.2 ∈ Q ∧ s ∉ X.domain) ∨ Untouched X s.id) :
    Compatible Q X (s.swap z f ω g) := by
  intro u hu v hv hi
  rcases Pivot.square_mem h hv with rfl | ⟨_, hh⟩
  · rcases hs with ⟨hs, hn⟩ | hs
    · have hh : u.id.2 = v.id.2 := congrArg Prod.snd hi
      exact ⟨hh.symm ▸ (show v.id.2 ∈ Q from hs), fun he => hn (he ▸ hu)⟩
    exact False.elim (hs _ hu hi)
  have hh' : u.id.2 ∈ P := hc.marked hq hu
  rw [hi] at hh'
  exact False.elim (disjoint_left.mp he hh hh')

structure Board (q n : ℕ) where
  patch : Patch q n
  used : Finset (StrandID n)

namespace Board

variable {B : Board q n}

def Ready (B : Board q n) (Q P : Finset (Cell n)) (a : StrandID n) :=
  Guarded Q P B.used a ∧ Untouched B.patch a

structure Valid (B : Board q n) (H : SimpleGraph V) (f : Frame U q n)
    (ω : Placement n) (Q P : Finset (Cell n)) : Prop where
  subset : Q ⊆ P
  cert : Certified H f ω Q P B.used B.patch

noncomputable def add (B : Board q n) (G : Grant n) (Y : Patch q n) : Board q n :=
  ⟨B.patch.add Y, B.used ∪ G.use⟩

lemma Valid.add (h : B.Valid H f ω Q P) (hg : G.Valid R) (hd : Disjoint R P)
    (hy : Certified H f ω Q (P ∪ R) (B.used ∪ G.use) Y)
    (hc : Compatible Q B.patch Y) : (B.add G Y).Valid H f ω Q (P ∪ R) :=
  ⟨h.subset.trans subset_union_left, (h.cert.extend hg h.subset hd).add hy hc⟩

lemma Ready.add (h : B.Ready Q P a) (hg : G.Valid R) (hd : Disjoint R P)
    (hy : Untouched Y a) : (B.add G Y).Ready Q (P ∪ R) a :=
  ⟨hg.old hd h.1, h.2.add hy⟩

lemma Valid.ready (h : B.Valid H f ω Q P) (hg : G.Valid R) (hd : Disjoint R P)
    (ha : a ∈ G.guard) (hy : Untouched Y a) : (B.add G Y).Ready Q (P ∪ R) a := by
  refine ⟨hg.new h.cert.tracked h.subset hd ha, Untouched.add ?_ hy⟩
  intro t ht hi
  have hh : t.id.2 ∈ P := h.cert.marked h.subset ht
  rw [hi] at hh
  exact disjoint_left.mp hd (hg.inside _ (hg.uses ha)) hh

lemma Ready.marked (h : B.Ready Q P a) (hb : B.Valid H f ω Q P) : a.2 ∈ P \ Q :=
  hb.cert.tracked _ h.1.1

end Board

end LinearArboricity.Dense.Template
