import LinearArboricity.DenseWalkBudget

/-! A pivot names one original strand edge by its batch, step and
cell. Its two possible orientations have opposite departure ends. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
  {f : Frame U q n} {ω : Placement n} {x y : V} {i : Fin q}
  {s t : Pivot n} {d : Bool} {Q : Finset (Cell n)}

def level (u : Fin 21) (d : Bool) : Layer := if d then u.succ else u.castSucc

lemma level_step (u : Fin 21) (d : Bool) : consecutive (level u d) (level u (!d)) := by
  cases d
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma level_exists {k l} (h : consecutive k l) :
    ∃ u d, level u d = k ∧ level u (!d) = l := by
  rcases h with h | h
  · exact ⟨⟨k.val, by omega⟩, false, rfl, Fin.ext h⟩
  · exact ⟨⟨l.val, by omega⟩, true, Fin.ext h, rfl⟩

noncomputable def Pivot.vertex (s : Pivot n) (f : Frame U q n)
    (ω : Placement n) (d : Bool) : V :=
  strand f ω s.1 s.ink.2 s.row (level s.2.1 d)

noncomputable def Pivot.layer (s : Pivot n) (d : Bool) := order s.1 (level s.2.1 d)

noncomputable def Pivot.paint (s : Pivot n) (f : Frame U q n) (ω : Placement n) :=
  f.paint ω s.1 s.ink.2

lemma Pivot.site (s : Pivot n) (f : Frame U q n) (ω : Placement n) (d : Bool) :
    site f (s.vertex f ω d) = s.layer d := strand_site _ _ _ _ _ _

lemma Pivot.layer_ne (s : Pivot n) (d : Bool) : s.layer d ≠ s.layer (!d) :=
  (order s.1).injective.ne (consecutive_ne (level_step s.2.1 d))

lemma Pivot.owner_eq (s : Pivot n) (f : Frame U q n) (ω : Placement n) (d : Bool) :
    owner f ω (s.vertex f ω d) (s.paint f ω) = s.2.2 := owner_strand _ _ _ _ _ _

lemma Pivot.vertex_eq (s : Pivot n) (f : Frame U q n) (ω : Placement n) (d : Bool) :
    s.vertex f ω d = f.place (s.layer d) (arrive ω (s.layer d) s.ink s.row) := by
  rw [place_arrive, layer]
  change s.vertex f ω d = strand f ω s.1 s.ink.2 s.row
    ((order s.1).symm (order s.1 (level s.2.1 d)))
  rw [Equiv.symm_apply_apply]
  rfl

def Pivot.present (s : Pivot n) (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n) :=
  H.Adj (s.vertex f ω false) (s.vertex f ω true)

lemma Pivot.present_iff (d : Bool) : s.present H f ω ↔
    (strips H f ω (s.paint f ω)).Adj (s.vertex f ω d) (s.vertex f ω (!d)) := by
  rw [paint, vertex, vertex, strips_strand, and_iff_left ⟨level_step _ _, rfl⟩]
  cases d
  · rfl
  · exact H.adj_comm _ _

def Pivot.names (s : Pivot n) (f : Frame U q n) (ω : Placement n)
    (d : Bool) (x y : V) (i : Fin q) :=
  s.paint f ω = i ∧ s.vertex f ω d = x ∧ s.vertex f ω (!d) = y

lemma pivot_exists (h : (strips H f ω i).Adj x y) : ∃ s : Pivot n, ∃ d, s.names f ω d x y i := by
  obtain ⟨j, c, rfl⟩ := paint_exists f ω i
  obtain ⟨k, a, rfl⟩ := strand_exists h.1.1.2.1 ω j c
  obtain ⟨l, b, rfl⟩ := strand_exists h.1.1.2.2 ω j c
  obtain ⟨_, hs, rfl⟩ := strips_strand.mp h
  obtain ⟨u, d, rfl, rfl⟩ := level_exists hs
  exact ⟨(j, u, c, a), d, rfl, rfl, rfl⟩

noncomputable def initialPivots (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (Q : Finset (Cell n)) : Finset (Pivot n) :=
  (univ ×ˢ (univ ×ˢ Q)).filter fun s => s.present H f ω

lemma mem_initialPivots :
    s ∈ initialPivots H f ω Q ↔ s.2.2 ∈ Q ∧ s.present H f ω := by
  simp [initialPivots]

lemma initialPivots_card (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (Q : Finset (Cell n)) : (initialPivots H f ω Q).card ≤ 231 * Q.card := by
  refine (card_filter_le _ _).trans ?_
  simp [Batch]
  omega

lemma Pivot.names.initial (hn : s.names f ω d x y i)
    (h : (strips H f ω i).Adj x y) (hq : owner f ω x i ∈ Q) :
    s ∈ initialPivots H f ω Q := by
  obtain ⟨rfl, rfl, rfl⟩ := hn
  rw [Pivot.owner_eq] at hq
  exact mem_initialPivots.mpr ⟨hq, (s.present_iff d).mpr h⟩

end LinearArboricity.Dense.Template
