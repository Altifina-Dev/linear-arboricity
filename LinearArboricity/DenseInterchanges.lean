import LinearArboricity.DenseSchedule

/-! Uniform reduction to interchanging the assigned edges and joining
the components, starting at v44 §5.3 line 1783. -/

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

lemma Schedule.total (h : Schedule H Q D R z w p) (hs : Sites D Q z)
    (hb : Bounded f B m μ δ) : (h.final.all.card : ℝ) ≤ 30728384720 * μ * m ^ 2 := by
  have hh : (h.final.all.card : ℝ) ≤ Q.card + 11 * (231 * (Q.card : ℝ) +
      66 * (arrows D.polygons).card) := by
    have := h.bounds.total
    unfold walkOps at this
    exact_mod_cast this
  linarith only [hh, hs.total, Plan.arrow_count hs R hb]

lemma Schedule.sparse (h : Schedule H Q D R z w p) (hs : RouteScale m μ δ) (l : Line n) :
    ((slice h.final.all l).card : ℝ) ≤ 280000000000 * δ * m := by
  have hh : ((slice h.final.all l).card : ℝ) ≤ WalkMarks.load h.t h.d := by
    exact_mod_cast h.bounds.sparse h.budget.initial (fun _ => le_rfl) l
  unfold WalkMarks.load at hh
  push_cast at hh
  linarith only [hh, h.narrow, h.limited, hs.wide]

def Interchanges : Prop :=
  ∃ μ δ : ℝ, 0 < μ ∧ μ ≤ 1 / 20 ∧ 0 < δ ∧ δ ≤ 1 / 100000000000000 ∧ 150000 * μ ≤ δ ^ 2 ∧
  ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V]
    {m n q : ℕ} [NeZero n], N ≤ m →
    ∀ {H : SimpleGraph V} {U : Finset V} {T I : Fin q → Finset V}
      {p : Fin q → V → V} {f : Frame U q n} {F : Fin q → SimpleGraph V}
      {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}
      {B : Book (strips H f ω) (required H f T I F ω g)}
      {D : Plan f ω P B m μ δ} {R Q z w p'},
      Prepared H U T I p m n μ f F → Balanced H f T I F m μ ω →
      Rerouted H f T I F ω m μ δ P g → Bounded f B m μ δ →
      WalkInput D R Q z w p' → RouteScale m μ δ → Schedule H Q D R z w p' →
      ∃ K, Changed H f F (internal H f T I F ω g) T D R z K

theorem walks_of_interchanges (h : Interchanges.{u}) : WalkCorrection.{u} := by
  obtain ⟨μ, δ, hμ, hs, hd, hd', hg, N, ha⟩ := h
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / δ)
  refine ⟨μ, δ, hμ, hs, hd, by linarith only [hd'], hg, max N L, ?_⟩
  intro V fV nV m n q hn hm H U T I p f F ω P g B D R Q z w p' hpre hb hr hB hW
  have hw : 2 ≤ δ * m :=
    ((div_lt_iff₀' hd).mp (hL.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) hm)))).le
  have hscale : RouteScale m μ δ := ⟨hμ, by linarith only [hd'], hw, hg⟩
  obtain ⟨S⟩ := hW.schedule hr hpre.width hB hb hscale hd'
  exact ha (le_trans (le_max_left _ _) hm) hpre hb hr hB hW hscale S

theorem layouts_of_interchanges (h : Interchanges.{u}) : TemplateLayouts.{u} :=
  layouts_of_walks (walks_of_interchanges h)

theorem extension_of_interchanges (h : Interchanges.{u}) : DenseExtension.{u} :=
  extension_of_walks (walks_of_interchanges h)

end LinearArboricity.Dense.Template
