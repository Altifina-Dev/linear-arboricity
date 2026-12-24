import LinearArboricity.DenseAuxColors

/-! Uniform selection of the data used to replace requests. The corners
of a polygon are occurrences of auxiliary colors, so equal colors
at nonadjacent corners cause no identification of polygon vertices. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F L : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ}
  {f : Frame U q n} {ω : Placement n} {P Q : Finset (Cell n)} {g : Job n → Label n}
  {r : Fin q → V → ℕ} {B : Book L r}

structure Plan (f : Frame U q n) (ω : Placement n) (P : Finset (Cell n))
    (B : Book L r) (m : ℕ) (μ δ : ℝ) where
  cycle : CycleForm source B.dest
  polygons : Finset (Finset (Requests L r))
  batch : Requests L r → Batch
  label : Requests L r → Label n
  marks : Finset (Cell n)
  triangles : Polygon.Triangulates cycle.next polygons
  distinct : DistinctBatches f ω cycle polygons batch
  chosen : Chosen f ω P marks batch label m μ δ

theorem plan_exists (h : Bounded f B m μ δ) (hl : Located f L r)
    (hr : Rerouted H f T I F ω m μ δ P g) (hs : RouteScale m μ δ) (hd : δ ≤ 1 / 100)
    (hw : m = 2 * n) : Nonempty (Plan f ω P B m μ δ) := by
  obtain ⟨C⟩ := h.cycles
  obtain ⟨A, hA⟩ := Polygon.triangulate C.next
  obtain ⟨b, hb⟩ := choose_batches f ω C hA
  obtain ⟨Q, a, ha⟩ := h.choose_aux hl hr hs hd hw b
  exact ⟨⟨C, A, b, a, Q, hA, hb, ha⟩⟩

noncomputable def Plan.color (D : Plan f ω P B m μ δ) :=
  auxColor f ω D.batch D.label

noncomputable def Plan.cell (D : Plan f ω P B m μ δ) :=
  auxCell f ω D.batch D.label

omit [NeZero n] in
lemma Plan.inks (D : Plan f ω P B m μ δ) (e : Requests L r) :
    (f.placed ω).inks (D.color e) = (D.batch e, D.label e) :=
  f.placed_paint _ _ _

lemma Plan.clean (D : Plan f ω P B m μ δ) (hr : Rerouted H f T I F ω m μ δ P g)
    (e : Requests L r) :
    Clean H f T I F ω (D.batch e) (D.label e) (D.cell e).2 :=
  clean_of_available (x := D.cell e)
    (fun h => (mem_sdiff.mp (D.chosen.fresh e)).2 (hr.covers h)) _

/-- Remaining work after choosing auxiliary colors. -/
def PlannedCorrection : Prop :=
  ∃ μ δ : ℝ, 0 < μ ∧ μ ≤ 1 / 20 ∧ 0 < δ ∧ δ ≤ 1 / 100 ∧ 150000 * μ ≤ δ ^ 2 ∧
  ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V]
    {m n q : ℕ} [NeZero n], N ≤ m →
    ∀ {H : SimpleGraph V} {U : Finset V} {T I : Fin q → Finset V}
      {p : Fin q → V → V} {f : Frame U q n} {F : Fin q → SimpleGraph V}
      {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}
      {B : Book (strips H f ω) (required H f T I F ω g)},
      Prepared H U T I p m n μ f F → Balanced H f T I F m μ ω →
      Rerouted H f T I F ω m μ δ P g → Bounded f B m μ δ →
      Nonempty (Plan f ω P B m μ δ) →
      ∃ K, Fulfilled H f F (internal H f T I F ω g) T B K

theorem requests_of_planned (h : PlannedCorrection.{u}) : RequestCorrection.{u} := by
  obtain ⟨μ, δ, hp, hs, hd, hd', hg, N, ha⟩ := h
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / δ)
  have he : δ ≤ 1 / 20 := by linarith only [hd']
  refine ⟨μ, δ, hp, hs, hd, he, hg, max N L, ?_⟩
  intro V fV nV m n q hn hm H U T I p f F ω P g B hpre hb hr hB
  have hw : 2 ≤ δ * m :=
    ((div_lt_iff₀' hd).mp (hL.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) hm)))).le
  exact ha (le_trans (le_max_left _ _) hm) hpre hb hr hB
    (plan_exists hB (located H f ω _) hr ⟨hp, he, hw, hg⟩ hd' hpre.width)

theorem layouts_of_planned (h : PlannedCorrection.{u}) : TemplateLayouts.{u} :=
  layouts_of_requests (requests_of_planned h)

end LinearArboricity.Dense.Template
