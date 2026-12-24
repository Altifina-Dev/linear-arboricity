import LinearArboricity.DenseJoinAll

/-! All switches needed for the walks in §5.3, including the
unrequested switches on occupied strands. -/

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
  {w : Arrow (Requests L r) → V} {p : Arrow (Requests L r) → Arrow (Requests L r)}

noncomputable def Plan.cursor (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
    (z : Triple (Requests L r) → Label n) (w : Arrow (Requests L r) → V)
    (s : Arrow (Requests L r) → Pivot n) (y : Pivot n → Label n) (a : Arrow (Requests L r)) :=
  resume ω (s a) (y (s a)) (D.exit R z w a)

omit [NeZero n] in
lemma Plan.leftCost_eq (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
    (z : Triple (Requests L r) → Label n) (w : Arrow (Requests L r) → V)
    (s : Arrow (Requests L r) → Pivot n) (y : Pivot n → Label n) (l : Line n) :
    leftCost (arrows D.polygons) (D.cursor R z w s y) (D.atInk R z) l =
      65 * (D.walkUses R z l.2).card := by
  unfold leftCost walkUses
  refine congrArg (65 * ·) (congrArg card ?_)
  ext a
  simp only [mem_filter]
  exact and_congr_right (fun _ => or_comm)

omit [NeZero n] in
lemma WalkInput.connectable {B : Book (strips H f ω) r}
    {D : Plan f ω P B m μ δ} {R : Rotor D.polygons}
    {z : Triple (Requests (strips H f ω) r) → Label n} {w p}
    (h : WalkInput D R Q z w p)
    (s : Arrow (Requests (strips H f ω) r) → Pivot n) (y : Pivot n → Label n) :
    Connectable (arrows D.polygons) p (D.cursor R z w s y) (D.atInk R z) := by
  intro a ha
  obtain ⟨k, _, hk, hc⟩ := (h.sequence ha).connection (h.match_colors a ha) (h.distinct a ha)
  exact ⟨(h.distinct a ha).symm, k, hk, hc⟩

structure Schedule (H : SimpleGraph V) (Q : Finset (Cell n))
    (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
    (z : Triple (Requests L r) → Label n) (w : Arrow (Requests L r) → V)
    (p : Arrow (Requests L r) → Arrow (Requests L r)) where
  t : ℕ
  d : ℕ
  start : Arrow (Requests L r) → Pivot n
  orientation : Arrow (Requests L r) → Bool
  choice : Pivot n → Label n
  begun : WalkMarks n
  final : WalkMarks n
  launch : Launch (arrows D.polygons) H f ω Q (D.changeAt R z) w start orientation
  opening : Begun Q (initialPivots H f ω Q) t ω
    (launchExits (arrows D.polygons) start (D.exit R z w)) begun choice
  walks : LinkedAll ω t p (D.cursor R z w start choice) (D.atInk R z)
    (arrows D.polygons) begun final
  budget : WalkBudget Q m t d (walkOps Q (arrows D.polygons))
  bounds : WalkMarks.Bounds Q t (walkOps Q (arrows D.polygons)) (fun _ => d) final
  narrow : (t : ℝ) ≤ 7000 * δ * m
  limited : (d : ℝ) ≤ 10000000 * δ * m

theorem WalkInput.schedule {B : Book (strips H f ω) (required H f T I F ω g)}
    {D : Plan f ω P B m μ δ} {R : Rotor D.polygons}
    {z : Triple (Requests (strips H f ω) (required H f T I F ω g)) → Label n} {w p}
    (h : WalkInput D R Q z w p) (hr : Rerouted H f T I F ω m μ δ P g)
    (hw : m = 2 * n) (hb : Bounded f B m μ δ) (hs : Balanced H f T I F m μ ω)
    (hg : RouteScale m μ δ) (hd : δ ≤ 1 / 100000000000000) :
    Nonempty (Schedule H Q D R z w p) := by
  obtain ⟨t, d, hB, ht, hd', hc⟩ := h.sites.walk_budget R hb hg hd
  obtain ⟨s, dir, M, y, hl, hy⟩ := h.begin hr hw hB hc
  have ha := hl.active hy (fun _ _ => rfl)
  obtain ⟨N, hn, hb'⟩ := (h.connectable s y).realize h.pairs ha hs hw hB hy.bounds
    (by have := initialPivots_card H f ω Q; unfold walkOps; omega)
    (by
      intro l
      rw [D.leftCost_eq]
      have := D.opening_cost R z w s (initialPivots H f ω Q) l
      have hh := hc l.2
      omega)
  exact ⟨⟨t, d, s, dir, y, M, N, hl, hy, hn, hB, hb', ht, hd'⟩⟩

end LinearArboricity.Dense.Template
