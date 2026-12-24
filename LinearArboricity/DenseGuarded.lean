import LinearArboricity.DenseSwapping

/-! A protected partner can never be used in a later switch. We keep
track of the batch as well as the cell, since simultaneous choices in
different batches may have equal coordinates. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {n : ℕ} {a b : StrandID n} {P Q X Y : Finset (Cell n)} {L J : Finset (StrandID n)}

/-- A distinct strand in the same color joined by one of the end matchings. -/
def Mate (a b : StrandID n) : Prop :=
  b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ b ≠ a ∧
    (b.2.2 = rho a.2.1 a.2.2 ∨ b.2.2 = lastRow a.2.1 a.2.2)

lemma Mate.three_mem (h : Mate a b) : b.2 ∈ three a.2.1 a.2.2 := by
  obtain ⟨_, hc, _, hr⟩ := h
  simp only [three, mem_insert, mem_singleton]
  exact Or.inr (hr.imp (fun he => Prod.ext hc he) (fun he => Prod.ext hc he))

/-- L contains all the fresh strands that may be changed. -/
def Tracked (Q P : Finset (Cell n)) (L : Finset (StrandID n)) :=
  ∀ a ∈ L, a.2 ∈ P \ Q

def Guarded (Q P : Finset (Cell n)) (L : Finset (StrandID n)) (a : StrandID n) :=
  a ∈ L ∧ ∀ b, Mate a b → b.2 ∈ P \ Q ∧ b ∉ L

/-- A set of new permissions with a specified list of guarded strands. -/
structure Grant (n : ℕ) where
  use : Finset (StrandID n)
  guard : Finset (StrandID n)

namespace Grant

variable {G G' : Grant n}

def add (G G' : Grant n) : Grant n := ⟨G.use ∪ G'.use, G.guard ∪ G'.guard⟩

def apart (G G' : Grant n) : Prop := ∀ i ∈ G.use, ∀ j ∈ G'.use, i.1 ≠ j.1

structure Valid (G : Grant n) (X : Finset (Cell n)) : Prop where
  inside : ∀ i ∈ G.use, i.2 ∈ X
  uses : G.guard ⊆ G.use
  avoids : ∀ i ∈ G.guard, ∀ j, Mate i j → j.2 ∈ X ∧ j ∉ G.use

lemma Valid.add (h : G.Valid X) (h' : G'.Valid Y) (ha : G.apart G') :
    (G.add G').Valid (X ∪ Y) := by
  refine ⟨?_, union_subset_union h.uses h'.uses, ?_⟩
  · intro i hi
    exact mem_union.mpr ((mem_union.mp hi).imp (h.inside i) (h'.inside i))
  · intro i hi j hm
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨hj, hn⟩ := h.avoids _ hi _ hm
      exact ⟨mem_union_left _ hj, fun he => ha _ (h.uses hi) _ ((mem_union.mp he).resolve_left hn)
        hm.1.symm⟩
    obtain ⟨hj, hn⟩ := h'.avoids _ hi _ hm
    exact ⟨mem_union_right _ hj, fun he => ha _ ((mem_union.mp he).resolve_right hn) _
      (h'.uses hi) hm.1⟩

lemma Valid.track (h : G.Valid X) (ht : Tracked Q P L)
    (hq : Q ⊆ P) (hd : Disjoint X P) : Tracked Q (P ∪ X) (L ∪ G.use) := by
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · exact sdiff_subset_sdiff subset_union_left (Subset.refl _) (ht _ hi)
  · exact mem_sdiff.mpr ⟨mem_union_right _ (h.inside _ hi),
      fun he => disjoint_left.mp hd (h.inside _ hi) (hq he)⟩

lemma Valid.new (h : G.Valid X) (ht : Tracked Q P L)
    (hq : Q ⊆ P) (hd : Disjoint X P) (ha : a ∈ G.guard) :
    Guarded Q (P ∪ X) (L ∪ G.use) a := by
  refine ⟨mem_union_right _ (h.uses ha), ?_⟩
  intro b hb
  obtain ⟨hi, hn⟩ := h.avoids a ha b hb
  have hh : b.2 ∉ P := disjoint_left.mp hd hi
  refine ⟨mem_sdiff.mpr ⟨mem_union_right _ hi, fun he => hh (hq he)⟩, ?_⟩
  exact fun he => hh (mem_sdiff.mp (ht b ((mem_union.mp he).resolve_right hn))).1

lemma Valid.old (h : G.Valid X) (hd : Disjoint X P) (ha : Guarded Q P L a) :
    Guarded Q (P ∪ X) (L ∪ G.use) a := by
  refine ⟨mem_union_left _ ha.1, ?_⟩
  intro b hb
  obtain ⟨hi, hn⟩ := ha.2 b hb
  exact ⟨sdiff_subset_sdiff subset_union_left (Subset.refl _) hi, fun he =>
    disjoint_left.mp hd (h.inside b ((mem_union.mp he).resolve_left hn)) (mem_sdiff.mp hi).1⟩

end Grant

end LinearArboricity.Dense.Template
