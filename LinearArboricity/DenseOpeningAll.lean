import LinearArboricity.DenseOpening

/-! Simultaneous construction of all first switches in §5.3. We also
process the unrequested edges of all initially occupied cells. -/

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
  {t d k : ℕ}

lemma WalkBudget.begin (h : WalkBudget Q m t d k) (hm : m = 2 * n) (ω : Placement n)
    (S : Finset (Pivot n)) (Z : Pivot n → Finset (Exit n))
    (hk : S.card ≤ k) (hc : ∀ l, openingCost S Z l ≤ d)
    (hq : ∀ s ∈ S, s.2.2 ∈ Q) (he : ∀ s ∈ S, (Z s).card ≤ 2) :
    ∃ M z, Begun Q S t ω Z M z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_, _, begun_empty h.initial ω Z⟩
  | @insert s S hs ih =>
    have hk' : S.card ≤ k := (card_le_card (subset_insert _ _)).trans hk
    have hc' (l) := (openingCost_mono (subset_insert s S) Z l).trans (hc l)
    obtain ⟨M, z, hz⟩ := ih hk' hc' (fun u hu => hq u (mem_insert_of_mem hu))
      (fun u hu => he u (mem_insert_of_mem hu))
    have ha := h.capacity hz.bounds hk' hc'
    have hw : 11 * (WalkMarks.load t d + 2 * t) < n := by
      have hh := h.margin
      omega
    have he' := he s (mem_insert_self _ _)
    obtain ⟨y, hy⟩ := ha.advance hw ω s he'
    exact ⟨_, _, hz.insert hs (hq _ (mem_insert_self _ _)) he' hy⟩

noncomputable def Plan.exit (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
    (z : Triple (Requests L r) → Label n) (w : Arrow (Requests L r) → V)
    (a : Arrow (Requests L r)) : Exit n := (site f (w a), D.toInk R z a)

omit [NeZero n] in
lemma Plan.opening_cost (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
    (z : Triple (Requests L r) → Label n) (w : Arrow (Requests L r) → V)
    (s : Arrow (Requests L r) → Pivot n) (S : Finset (Pivot n)) (l : Line n) :
    openingCost S (launchExits (arrows D.polygons) s (D.exit R z w)) l ≤
      (D.walkUses R z l.2).card := by
  refine (openingCost_le _ _ _ _ _).trans (card_le_card ?_)
  intro a ha
  obtain ⟨ha, he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, Or.inr he⟩

lemma WalkInput.begin {B : Book (strips H f ω) (required H f T I F ω g)}
    {D : Plan f ω P B m μ δ} {R : Rotor D.polygons}
    {z : Triple (Requests (strips H f ω) (required H f T I F ω g)) → Label n} {w p}
    (h : WalkInput D R Q z w p) (hr : Rerouted H f T I F ω m μ δ P g)
    (hw : m = 2 * n) (hb : WalkBudget Q m t d (walkOps Q (arrows D.polygons)))
    (hc : ∀ c, 66 * (D.walkUses R z c).card ≤ d) :
    ∃ s dir M y, Launch (arrows D.polygons) H f ω Q (D.changeAt R z) w s dir ∧
      Begun Q (initialPivots H f ω Q) t ω (launchExits (arrows D.polygons) s (D.exit R z w)) M y := by
  obtain ⟨s, dir, hs⟩ := h.launch hr
  have hk : (initialPivots H f ω Q).card ≤ walkOps Q (arrows D.polygons) :=
    (initialPivots_card H f ω Q).trans (Nat.le_add_right _ _)
  have hc' (l) := (D.opening_cost R z w s (initialPivots H f ω Q) l).trans
    (show (D.walkUses R z l.2).card ≤ d by have hh := hc l.2; omega)
  obtain ⟨M, y, hy⟩ := hb.begin hw ω _ _ hk hc' (fun _ hu => (mem_initialPivots.mp hu).1)
    (fun u _ => hs.two _ u)
  exact ⟨s, dir, M, y, hs, hy⟩

end LinearArboricity.Dense.Template
