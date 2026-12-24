import LinearArboricity.DenseItinerary

/-! The prescribed first and last edges determine a bounded alternating
sequence of layers for every pair of requests. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

open Polygon

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {L : Fin q → SimpleGraph V} {μ δ : ℝ} {f : Frame U q n} {ω : Placement n}
  {P Q : Finset (Cell n)} {r : Fin q → V → ℕ} {B : Book L r} {D : Plan f ω P B m μ δ}
  {R : Rotor D.polygons} {z : Triple (Requests L r) → Label n}
  {x y : V} {i : Fin q}

omit [Fintype V] [NeZero n] in
lemma strand_site (f : Frame U q n) (ω : Placement n) (j : Batch)
    (c a : Label n) (k : Layer) : site f (strand f ω j c a k) = order j k := by
  rw [site, dif_pos (strand_mem _ _ _ _ _ _)]
  exact congrArg Prod.fst (f.coords.apply_symm_apply (order j k,
    ω (j, some (layer j k)) (tag (parity k) c a)))

omit [Fintype V] [NeZero n] in
lemma strip_step (h : (strips H f ω i).Adj x y) :
    Step ((f.placed ω).inks i).1 (site f x) (site f y) := by
  obtain ⟨j, c, rfl⟩ := paint_exists f ω i
  obtain ⟨k, a, rfl⟩ := strand_exists h.1.1.2.1 ω j c
  obtain ⟨l, b, rfl⟩ := strand_exists h.1.1.2.2 ω j c
  simp only [Step, f.placed_paint, strand_site, Equiv.symm_apply_apply]
  exact (strips_strand.mp h).2.1

def Sequence (f : Frame U q n) (ω : Placement n) (a b : Change V q) (x y : V) : Prop :=
  let j := ((f.placed ω).inks a.fromColor).1
  let j' := ((f.placed ω).inks a.toColor).1
  let i := ((f.placed ω).inks b.fromColor).1
  Step j (site f a.vertex) (site f x) ∧ Step i (site f y) (site f b.vertex) ∧
  ∃ k : ℕ, 22 ≤ k ∧ k ≤ 65 ∧ stepBatch j' j k = i ∧
    ∃ s : ℕ → Layer, s 0 = site f x ∧ s k = site f y ∧
      ∀ l, l < k → Step (stepBatch j' j l) (s l) (s (l + 1))

omit [NeZero n] in
theorem WalkInput.sequence {B : Book (strips H f ω) r}
    {D : Plan f ω P B m μ δ} {R : Rotor D.polygons}
    {z : Triple (Requests (strips H f ω) r) → Label n} {w p}
    (h : WalkInput D R Q z w p) {a} (ha : a ∈ arrows D.polygons) :
    Sequence f ω (D.changeAt R z a) (D.changeAt R z (p a)) (w a) (w (p a)) := by
  have hb := (h.pairs a ha).1
  refine ⟨strip_step (h.starts.edge a ha), (strip_step (h.starts.edge _ hb)).symm, ?_⟩
  let b := fun i => ((f.placed ω).inks i).1
  let A := D.changeAt R z a
  let C := D.changeAt R z (p a)
  have he : b C.fromColor = b A.toColor ∨ b C.fromColor = b A.fromColor := by
    rcases h.match_colors a ha with ⟨he, _⟩ | ⟨_, he⟩
    · exact .inr (congrArg b he.symm)
    · exact .inl (congrArg b he.symm)
  obtain ⟨k, hk, hl, hp, hn⟩ := itinerary (h.distinct a ha).symm
    (site f (w a)) (site f (w (p a))) he
  exact ⟨k, hk, hl, hn, hp.sequence⟩

end LinearArboricity.Dense.Template
