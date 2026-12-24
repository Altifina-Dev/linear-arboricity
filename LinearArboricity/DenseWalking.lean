import LinearArboricity.DenseStarts

/-! Uniform reduction to alternating walks and the final component
mergers in §5. The paired requests, their starting edges and all
initial reservations are now present. -/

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

structure WalkInput (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
    (Q : Finset (Cell n)) (z : Triple (Requests L r) → Label n)
    (w : Arrow (Requests L r) → V) (p : Arrow (Requests L r) → Arrow (Requests L r)) : Prop where
  sites : Sites D Q z
  starts : Starts D R z w
  pairs : PairsOn (arrows D.polygons) p
  match_colors : ∀ a ∈ arrows D.polygons, SamePair (D.changeAt R z a) (D.changeAt R z (p a))
  distinct : ∀ a ∈ arrows D.polygons, ((f.placed ω).inks (D.changeAt R z a).fromColor).1 ≠
    ((f.placed ω).inks (D.changeAt R z a).toColor).1
  overlap : ∀ a ∈ arrows D.polygons, ∀ b ∈ arrows D.polygons, a ≠ b →
    Shared (D.changeAt R z) w a b →
    (∃ e e', a = retained e ∧ b = retained e' ∧ clash B e e') ∧
      ((f.placed ω).inks (D.changeAt R z a).toColor).1 ≠
        ((f.placed ω).inks (D.changeAt R z b).toColor).1

lemma walk_input (hc : Nat.Coprime n 30) (hr : Rerouted H f T I F ω m μ δ P g)
    {B : Book (strips H f ω) (required H f T I F ω g)}
    (D : Plan f ω P B m μ δ) (hb : Bounded f B m μ δ)
    (hs : RouteScale m μ δ) (hd : δ ≤ 1 / 50000) (hw : m = 2 * n) :
    ∃ R Q z w p, WalkInput D R Q z w p := by
  obtain ⟨R⟩ := rotor_exists D.triangles
  obtain ⟨Q, z, hz⟩ := D.sites hb hs hd hw
  obtain ⟨w, hw⟩ := starts_exist hr hz R
  obtain ⟨p, hp, hp'⟩ := D.pairs R z
  exact ⟨R, Q, z, w, p, hz, hw, hp, hp', fun _ => D.different_batches R z,
    fun _ ha _ hb => starts_shared hc hr hz hw ha hb⟩

structure Changed (H : SimpleGraph V) (f : Frame U q n)
    (F J : Fin q → SimpleGraph V) (T : Fin q → Finset V)
    (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
    (z : Triple (Requests L r) → Label n) (K : Fin q → SimpleGraph V) : Prop where
  inside : ∀ i, K i ≤ between H f
  unique : ∀ x y, (between H f).Adj x y ↔ ∃! i, (K i).Adj x y
  effect : Implements D R z K
  connected : ∀ i, ∀ x ∈ U, 0 < (F i).degree x + (J i).degree x + (K i).degree x →
    ∃ t ∈ T i, (F i ⊔ (J i ⊔ K i)).Reachable x t

/-- Remaining construction starting at v44 line 1702. -/
def WalkCorrection : Prop :=
  ∃ μ δ : ℝ, 0 < μ ∧ μ ≤ 1 / 20 ∧ 0 < δ ∧ δ ≤ 1 / 50000 ∧ 150000 * μ ≤ δ ^ 2 ∧
  ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V]
    {m n q : ℕ} [NeZero n], N ≤ m →
    ∀ {H : SimpleGraph V} {U : Finset V} {T I : Fin q → Finset V}
      {p : Fin q → V → V} {f : Frame U q n} {F : Fin q → SimpleGraph V}
      {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}
      {B : Book (strips H f ω) (required H f T I F ω g)}
      {D : Plan f ω P B m μ δ} {R Q z w p'},
      Prepared H U T I p m n μ f F → Balanced H f T I F m μ ω →
      Rerouted H f T I F ω m μ δ P g → Bounded f B m μ δ →
      WalkInput D R Q z w p' →
      ∃ K, Changed H f F (internal H f T I F ω g) T D R z K

theorem planned_of_walks (h : WalkCorrection.{u}) : PlannedCorrection.{u} := by
  obtain ⟨μ, δ, hp, hs, hd, hd', hg, N, ha⟩ := h
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / δ)
  refine ⟨μ, δ, hp, hs, hd, by linarith only [hd'], hg, max N L, ?_⟩
  intro V fV nV m n q hn hm H U T I p f F ω P g B hpre hb hr hB hD
  have hw : 2 ≤ δ * m :=
    ((div_lt_iff₀' hd).mp (hL.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) hm)))).le
  obtain ⟨D⟩ := hD
  obtain ⟨R, Q, z, w, p', hW⟩ := walk_input hpre.coprime hr D hB
    ⟨hp, by linarith only [hd'], hw, hg⟩ hd' hpre.width
  obtain ⟨K, hK⟩ := ha (le_trans (le_max_left _ _) hm) hpre hb hr hB hW
  exact ⟨K, hK.inside, hK.unique, (D.effects R z K).mp hK.effect, hK.connected⟩

theorem layouts_of_walks (h : WalkCorrection.{u}) : TemplateLayouts.{u} :=
  layouts_of_planned (planned_of_walks h)

theorem extension_of_walks (h : WalkCorrection.{u}) : DenseExtension.{u} :=
  extension_of_requests (requests_of_planned (planned_of_walks h))

end LinearArboricity.Dense.Template
