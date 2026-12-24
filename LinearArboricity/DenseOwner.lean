import LinearArboricity.DenseImplements

/-! The strand containing a given vertex in a given color. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F L : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ}
  {f : Frame U q n} {ω : Placement n} {P Q : Finset (Cell n)} {g : Job n → Label n}
  {r : Fin q → V → ℕ} {B : Book L r} {x y : V} {i : Fin q}

noncomputable def owner (f : Frame U q n) (ω : Placement n) (x : V) (i : Fin q) : Cell n :=
  let p := (f.placed ω).inks i
  entry (through f ω p.1 x) p.2

omit [NeZero n] [Fintype V] in
lemma owner_paint (f : Frame U q n) (ω : Placement n) (x : V) (j : Batch) (c : Label n) :
    owner f ω x (f.paint ω j c) = (c, axis false (through f ω j x) c) := by
  simp only [owner, f.placed_paint]
  rfl

omit [NeZero n] [Fintype V] in
lemma owner_strand (f : Frame U q n) (ω : Placement n) (j : Batch) (c a : Label n) (k : Layer) :
    owner f ω (strand f ω j c a k) (f.paint ω j c) = (c, a) := by
  rw [owner_paint]
  let x := strand f ω j c a k
  let u := axis false (through f ω j x) c
  let s := (order j).symm (site f x)
  have he : strand f ω j c u s = x := through_strand (strand_mem _ _ _ _ _ _) ω j c
  have hh : (s, u) = (k, a) := by
    rw [← placement_strand f ω j c u s, ← placement_strand f ω j c a k]
    exact congrArg _ (Subtype.ext he)
  have h2 : u = a := congrArg Prod.snd hh
  exact Prod.ext rfl h2

omit [NeZero n] [Fintype V] in
lemma owner_site (f : Frame U q n) (ω : Placement n) (i : Ink n) (z : Label n) :
    owner f ω (f.place 0 z) ((f.placed ω).inks.symm i) = reserved ω z i := by
  obtain ⟨j, c⟩ := i
  rw [← reserved_strand f ω (j, c)]
  exact owner_strand f ω j c _ _

omit [NeZero n] [Fintype V] in
lemma owner_edge (h : (strips H f ω i).Adj x y) : owner f ω x i = owner f ω y i := by
  obtain ⟨j, c, rfl⟩ := paint_exists f ω i
  obtain ⟨k, a, rfl⟩ := strand_exists h.1.1.2.1 ω j c
  obtain ⟨l, b, rfl⟩ := strand_exists h.1.1.2.2 ω j c
  obtain ⟨_, _, rfl⟩ := strips_strand.mp h
  rw [owner_strand, owner_strand]

lemma Rerouted.original_mark (hr : Rerouted H f T I F ω m μ δ P g)
    (e : Requests (strips H f ω) (required H f T I F ω g)) :
    owner f ω e.1 (source e) ∈ P := by
  by_contra hn
  obtain ⟨j, c, he⟩ := paint_exists f ω (source e)
  obtain ⟨k, a, hx⟩ := strand_exists (located H f ω _ e) ω j c
  rw [← he, ← hx, owner_strand] at hn
  have hh := source_excess e
  rw [← he, ← hx, hr.unmarked_eq hn] at hh
  exact Nat.lt_irrefl _ hh

lemma Rerouted.fresh_edge (hr : Rerouted H f T I F ω m μ δ P g)
    (hx : x ∈ f.layers) (hn : owner f ω x i ∉ P) : ∃ y, (strips H f ω i).Adj x y := by
  obtain ⟨j, c, rfl⟩ := paint_exists f ω i
  obtain ⟨k, a, rfl⟩ := strand_exists hx ω j c
  rw [owner_strand] at hn
  have hc : Clean H f T I F ω j c a :=
    clean_of_available (x := (c, a)) (fun h => hn (hr.covers h)) j
  apply ((strips H f ω (f.paint ω j c)).degree_pos_iff_exists_adj _).mp
  rw [hc.degree]
  split <;> decide

end LinearArboricity.Dense.Template
