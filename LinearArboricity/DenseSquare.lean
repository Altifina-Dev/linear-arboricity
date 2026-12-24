import LinearArboricity.DenseObservation

/-! The four pivots of a switch. For each end of the center the
corresponding cross edge goes to the opposite end of the new row. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ}

lemma parity_level (k : Fin 21) (d : Bool) :
    parity (level k (!d)) = !parity (level k d) := by
  cases d
  · exact parity_succ k
  · simp [level, parity_succ]

namespace Pivot

def other (s : Pivot n) (z : Label n) : Pivot n := (s.1, s.2.1, s.ink.2, z)

def alt (s : Pivot n) (z : Label n) := auxiliary s.ink.2 s.row z

def cross (s : Pivot n) (z : Label n) (d : Bool) : Pivot n :=
  (s.1, s.2.1, s.alt z, if parity (level s.2.1 d) then z else s.row)

def square (s : Pivot n) (z : Label n) : Finset (Pivot n) :=
  {s, s.other z, s.cross z false, s.cross z true}

variable {s : Pivot n} {z : Label n}

lemma cross_ne (s : Pivot n) (z : Label n) (d : Bool) :
    s.cross z d ≠ s ∧ s.cross z d ≠ s.other z :=
  ⟨fun h => auxiliary_ne _ _ _ (congrArg (fun t : Pivot n => t.2.2.1) h),
    fun h => auxiliary_ne _ _ _ (congrArg (fun t : Pivot n => t.2.2.1) h)⟩

lemma other_ne (h : s.row.1 ≠ z.1) : s.other z ≠ s :=
  fun he => h (congrArg (fun t : Pivot n => t.row.1) he.symm)

lemma cross_distinct (h : s.row.1 ≠ z.1) (d : Bool) :
    (s.cross z d).id ≠ (s.cross z (!d)).id := by
  intro he
  have hh := congrArg (fun p : StrandID n => p.2.2.1) he
  simp only [id, cross, parity_level] at hh
  cases hd : parity (level s.2.1 d) <;> simp [hd] at hh
  · exact h hh
  · exact h hh.symm

lemma cross_start (h : s.row.1 ≠ z.1) (f : Frame U q n) (ω : Placement n) (d : Bool) :
    (s.cross z d).vertex f ω d = s.vertex f ω d := by
  have hl := (cross_colors s.ink.2 h).2
  simp only [vertex, cross, ink, row, alt]
  change f.vertex _ _ _ (tag _ (s.alt z) (if parity (level s.2.1 d) then z else s.row)) =
    f.vertex _ _ _ (tag _ s.ink.2 s.row)
  cases parity (level s.2.1 d) <;> simp [tag, alt, ← hl]

lemma cross_end (h : s.row.1 ≠ z.1) (f : Frame U q n) (ω : Placement n) (d : Bool) :
    (s.cross z d).vertex f ω (!d) = (s.other z).vertex f ω (!d) := by
  have hl := (cross_colors s.ink.2 h).1
  change f.vertex _ _ _ (tag (parity (level s.2.1 (!d))) (s.alt z)
      (if parity (level s.2.1 d) then z else s.row)) =
    f.vertex _ _ _ (tag (parity (level s.2.1 (!d))) s.ink.2 z)
  rw [parity_level]
  cases parity (level s.2.1 d) <;> simp [tag, alt, ← hl] <;> rfl

lemma other_mem (s : Pivot n) (z : Label n) : (s.other z).2.2 ∈ s.extra z := by
  simp [extra, five, three, other, ink]

lemma cross_mem (h : s.row.1 ≠ z.1) (d : Bool) : (s.cross z d).2.2 ∈ s.extra z := by
  obtain ⟨hl, hr⟩ := cross_colors s.ink.2 h
  simp only [extra, five, crossFirst, crossLast, hl, hr, cross, alt]
  split
  · exact mem_insert_of_mem (mem_insert_self _ _)
  · exact mem_insert_self _ _

lemma square_mem (h : s.row.1 ≠ z.1) {t : Pivot n} (ht : t ∈ s.square z) :
    t = s ∨ t.1 = s.1 ∧ t.2.2 ∈ s.extra z := by
  simp only [square, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, other_mem _ _⟩
  · exact Or.inr ⟨rfl, cross_mem h _⟩
  · exact Or.inr ⟨rfl, cross_mem h _⟩

end Pivot

end LinearArboricity.Dense.Template
