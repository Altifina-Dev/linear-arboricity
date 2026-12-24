import LinearArboricity.DenseGuarded

/-! The strands freed for use and the partners protected under R1
and R2. The two rules may be applied simultaneously across batches. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {n : ℕ} {s s' : Pivot n} {z z' : Label n} {ω : Placement n}
    {E : Finset (Exit n)} {a : StrandID n}

def Pivot.grant (s : Pivot n) (z : Label n) : Grant n where
  use := {(s.other z).id, (s.cross z false).id, (s.cross z true).id}
  guard := {(s.other z).id}

lemma Pivot.grant_batch (ha : a ∈ (s.grant z).use) : a.1 = s.1 := by
  simp only [grant, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> rfl

lemma Pivot.grant_valid (h : s.row.1 ≠ z.1) : (s.grant z).Valid (s.extra z) := by
  refine ⟨?_, singleton_subset_iff.mpr (mem_insert_self _ _), ?_⟩
  · intro a ha
    simp only [grant, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact s.other_mem z
    · exact cross_mem h false
    · exact cross_mem h true
  · intro i hi j hm
    rw [show i = (s.other z).id from mem_singleton.mp hi] at hm
    refine ⟨mem_insert_of_mem (mem_insert_of_mem hm.three_mem), ?_⟩
    intro he
    simp only [grant, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hm.2.2.1 rfl
    · exact auxiliary_ne _ _ _ hm.2.1
    · exact auxiliary_ne _ _ _ hm.2.1

def Diverse (s : Pivot n) (E : Finset (Exit n)) :=
  (∀ e ∈ E, s.1 ≠ e.2.1) ∧ ∀ e ∈ E, ∀ e' ∈ E, e.2.1 = e'.2.1 → e = e'

noncomputable def continuations (ω : Placement n) (s : Pivot n) (z : Label n) (E : Finset (Exit n)) :=
  E.image fun e => (resume ω s z e).id

noncomputable def continuingGrant (ω : Placement n) (s : Pivot n) (z : Label n)
    (E : Finset (Exit n)) : Grant n :=
  ⟨continuations ω s z E, continuations ω s z E⟩

noncomputable def advanceGrant (ω : Placement n) (s : Pivot n) (z : Label n) (E : Finset (Exit n)) :=
  (s.grant z).add (continuingGrant ω s z E)

lemma Diverse.continuing (h : Diverse s E) (ω : Placement n) (z : Label n) :
    (continuingGrant ω s z E).Valid (exitMarks ω s.ink z E) := by
  refine ⟨?_, Subset.refl _, ?_⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    exact ahead_subset ω s.ink z E (mem_image_of_mem _ he)
  · intro i hi j hm
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    refine ⟨mem_biUnion.mpr ⟨e, he, hm.three_mem⟩, ?_⟩
    intro hj
    obtain ⟨e', he', rfl⟩ := mem_image.mp hj
    have hh : e' = e := h.2 _ he' _ he hm.1
    exact hm.2.2.1 (by rw [hh])

lemma Diverse.valid (h : Diverse s E) (ho : s.row.1 ≠ z.1) (ω : Placement n) :
    (advanceGrant ω s z E).Valid (newly ω s z E) := by
  refine (Pivot.grant_valid ho).add (h.continuing ω z) ?_
  intro i hi j hj
  obtain ⟨e, he, rfl⟩ := mem_image.mp hj
  rw [Pivot.grant_batch hi]
  exact h.1 _ he

lemma meeting_valid (h : s.row.1 ≠ z.1) (h' : s'.row.1 ≠ z'.1)
    (hn : s.1 ≠ s'.1) :
    ((s.grant z).add (s'.grant z')).Valid (s.extra z ∪ s'.extra z') := by
  refine (Pivot.grant_valid h).add (Pivot.grant_valid h') ?_
  intro i hi j hj
  rwa [Pivot.grant_batch hi, Pivot.grant_batch hj]

end LinearArboricity.Dense.Template
