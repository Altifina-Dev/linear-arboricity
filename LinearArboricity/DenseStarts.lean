import LinearArboricity.DenseFresh

/-! Selection and possible sharing of starting edges for the paired
requests. Sharing is possible only at opposite ends of an original edge. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

open Polygon

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F L : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ}
  {f : Frame U q n} {ω : Placement n} {P Q : Finset (Cell n)} {g : Job n → Label n}
  {r : Fin q → V → ℕ} {B : Book L r} {D : Plan f ω P B m μ δ}
  {R : Rotor D.polygons} {z : Triple (Requests L r) → Label n}

structure Starts (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
    (z : Triple (Requests L r) → Label n) (w : Arrow (Requests L r) → V) : Prop where
  edge : ∀ a ∈ arrows D.polygons,
    (L (D.changeAt R z a).fromColor).Adj (D.changeAt R z a).vertex (w a)
  kept : ∀ e, w (retained e) = B.via e

lemma starts_exist (hr : Rerouted H f T I F ω m μ δ P g)
    {B : Book (strips H f ω) (required H f T I F ω g)}
    {D : Plan f ω P B m μ δ} {z : Triple (Requests (strips H f ω) (required H f T I F ω g))
      → Label n} (hs : Sites D Q z) (R : Rotor D.polygons) :
    ∃ w, Starts D R z w := by
  let c := D.changeAt R z
  have hh (a) : ∃ v, (a ∈ arrows D.polygons →
      (strips H f ω (c a).fromColor).Adj (c a).vertex v) ∧
        ∀ e, a = retained e → v = B.via e := by
    by_cases h : ∃ e, a = retained e
    · obtain ⟨e, rfl⟩ := h
      refine ⟨B.via e, fun _ => B.edge_adj e, ?_⟩
      intro e' he
      simp only [retained, Sum.inl.injEq, Prod.mk.injEq] at he
      exact congrArg B.via he.1
    have hn (v) : ∀ e, a = retained e → v = B.via e :=
      fun e he => False.elim (h ⟨e, he⟩)
    by_cases ha : a ∈ arrows D.polygons
    · have hx : (c a).vertex ∈ f.layers := Plan.start_in_layers (located _ _ _ _) ha
      have hf : owner f ω (c a).vertex (c a).fromColor ∉ P :=
        (mem_sdiff.mp (Plan.fresh_start (R := R) hs ha h)).2
      obtain ⟨v, hv⟩ := hr.fresh_edge hx hf
      exact ⟨v, fun _ => hv, hn _⟩
    · exact ⟨(c a).vertex, fun hh => False.elim (ha hh), hn _⟩
  choose w hw using hh
  exact ⟨w, fun a ha => (hw a).1 ha, fun e => (hw _).2 e rfl⟩

def Shared (A : Arrow (Requests L r) → Change V q) (w : Arrow (Requests L r) → V)
    (a b : Arrow (Requests L r)) : Prop :=
  ((A a).vertex = (A b).vertex ∧ w a = w b) ∨
    ((A a).vertex = w b ∧ w a = (A b).vertex)

omit [NeZero n] in
lemma fresh_shared {a b : Arrow (Requests L r)}
    (hs : Sites D Q z)
    (hm : ∀ e : Requests L r, owner f ω e.1 (source e) ∈ P)
    (ha : a ∈ arrows D.polygons) (hb : b ∈ arrows D.polygons)
    (hc : D.startCell R z a = D.startCell R z b)
    (hi : (D.changeAt R z a).fromColor = (D.changeAt R z b).fromColor)
    (hne : a ≠ b) : (∃ e, a = retained e) ∧ (∃ e, b = retained e) := by
  by_cases h : ∃ e, a = retained e
  · refine ⟨h, ?_⟩
    by_contra hn
    obtain ⟨e, rfl⟩ := h
    exact (mem_sdiff.mp (Plan.fresh_start (R := R) hs hb hn)).2
      (hc ▸ (show D.startCell R z (retained e) ∈ P from hm e))
  have hh := (mem_sdiff.mp (Plan.fresh_start (R := R) hs ha h)).2
  by_cases h' : ∃ e, b = retained e
  · obtain ⟨e, rfl⟩ := h'
    exact False.elim (hh (hc.symm ▸ (show D.startCell R z (retained e) ∈ P from hm e)))
  exact False.elim (hne (Plan.fresh_injective hs ha hb h h' hc hi))

theorem starts_shared (hc : Nat.Coprime n 30) (hr : Rerouted H f T I F ω m μ δ P g)
    {B : Book (strips H f ω) (required H f T I F ω g)}
    {D : Plan f ω P B m μ δ} {R : Rotor D.polygons}
    {z : Triple (Requests (strips H f ω) (required H f T I F ω g)) → Label n}
    {w : Arrow (Requests (strips H f ω) (required H f T I F ω g)) → V}
    (hs : Sites D Q z) (hw : Starts D R z w) {a b}
    (ha : a ∈ arrows D.polygons) (hb : b ∈ arrows D.polygons) (hne : a ≠ b)
    (h : Shared (D.changeAt R z) w a b) :
    (∃ e e', a = retained e ∧ b = retained e' ∧ clash B e e') ∧
      ((f.placed ω).inks (D.changeAt R z a).toColor).1 ≠
        ((f.placed ω).inks (D.changeAt R z b).toColor).1 := by
  let c := D.changeAt R z
  have he := hw.edge a ha
  have he' := hw.edge b hb
  have hh : (strips H f ω (c b).fromColor).Adj (c a).vertex (w a) := by
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · unfold c
      rw [hx, hy]
      exact he'
    · unfold c
      rw [hx, hy]
      exact he'.symm
  have hi : (c a).fromColor = (c b).fromColor :=
    ((strips_unique hc H f ω _ _).mp he.1).unique he hh
  have hm : D.startCell R z a = D.startCell R z b := by
    unfold Plan.startCell
    rw [show (D.changeAt R z a).fromColor = _ from hi]
    rcases h with ⟨hx, _⟩ | ⟨hx, _⟩
    · rw [hx]
    · rw [hx]
      exact (owner_edge he').symm
  obtain ⟨⟨e, rfl⟩, ⟨e', rfl⟩⟩ := fresh_shared hs hr.original_mark ha hb hm hi hne
  change source e = source e' at hi
  unfold Shared at h
  rw [hw.kept, hw.kept] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact False.elim (hne (congrArg retained (B.edge_inj h1 hi h2)))
  · have hh : clash B e e' := ⟨hi, h1, h2⟩
    refine ⟨⟨e, e', rfl, rfl, hh⟩, ?_⟩
    simp only [Plan.changeAt, D.inks]
    exact D.distinct.shared e e' hh

end LinearArboricity.Dense.Template
