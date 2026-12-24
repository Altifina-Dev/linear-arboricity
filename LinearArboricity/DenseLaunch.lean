import LinearArboricity.DensePivots

/-! Locating all starts on the set of occupied pivots. A pivot carries
at most two requests, one in each direction. -/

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

variable {E : Type*}

structure Launch (A : Finset E) (H : SimpleGraph V) (f : Frame U q n)
    (ω : Placement n) (Q : Finset (Cell n)) (c : E → Change V q) (w : E → V)
    (s : E → Pivot n) (d : E → Bool) : Prop where
  names : ∀ a ∈ A, (s a).names f ω (d a) (c a).vertex (w a) (c a).fromColor
  initial : ∀ a ∈ A, s a ∈ initialPivots H f ω Q
  separate : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → s a = s b → d a ≠ d b ∧
    ((f.placed ω).inks (c a).toColor).1 ≠ ((f.placed ω).inks (c b).toColor).1

lemma WalkInput.marked {B : Book (strips H f ω) (required H f T I F ω g)}
    {D : Plan f ω P B m μ δ} {R : Rotor D.polygons}
    {z : Triple (Requests (strips H f ω) (required H f T I F ω g)) → Label n} {w p}
    (h : WalkInput D R Q z w p) (hr : Rerouted H f T I F ω m μ δ P g)
    {a} (ha : a ∈ arrows D.polygons) : D.startCell R z a ∈ Q := by
  by_cases hn : ∃ e, a = retained e
  · obtain ⟨e, rfl⟩ := hn
    exact h.sites.extends_marks (D.chosen.extends_marks (hr.original_mark e))
  exact (mem_sdiff.mp (Plan.fresh_start h.sites ha hn)).1

lemma WalkInput.launch {B : Book (strips H f ω) (required H f T I F ω g)}
    {D : Plan f ω P B m μ δ} {R : Rotor D.polygons}
    {z : Triple (Requests (strips H f ω) (required H f T I F ω g)) → Label n} {w p}
    (h : WalkInput D R Q z w p) (hr : Rerouted H f T I F ω m μ δ P g) :
    ∃ s d, Launch (arrows D.polygons) H f ω Q (D.changeAt R z) w s d := by
  let c := D.changeAt R z
  have hh (a) : ∃ s : Pivot n, ∃ d, a ∈ arrows D.polygons →
      s.names f ω d (c a).vertex (w a) (c a).fromColor := by
    by_cases ha : a ∈ arrows D.polygons
    · obtain ⟨s, d, hs⟩ := pivot_exists (h.starts.edge a ha)
      exact ⟨s, d, fun _ => hs⟩
    exact ⟨(0, 0, (false, 0), (false, 0)), false, fun he => False.elim (ha he)⟩
  choose s d hs using hh
  refine ⟨s, d, hs, fun a ha => (hs a ha).initial (h.starts.edge a ha) (h.marked hr ha), ?_⟩
  intro a ha b hb hn he
  have ha' := (hs a ha).2
  have hb' := (hs b hb).2
  rw [← he] at hb'
  have hu : Shared c w a b := by
    unfold Shared
    rw [← ha'.1, ← ha'.2, ← hb'.1, ← hb'.2]
    cases d a <;> cases d b <;> simp
  obtain ⟨⟨e, e', ha'', hb'', hc⟩, hi⟩ := h.overlap a ha b hb hn hu
  refine ⟨fun hde => ?_, hi⟩
  rw [hde] at ha'
  have hx := ha'.1.symm.trans hb'.1
  rw [ha'', hb''] at hx
  change e.1 = e'.1 at hx
  exact (B.edge_adj e').ne (hx.symm.trans hc.2.1)

noncomputable def launchGroup (A : Finset E) (s : E → Pivot n) (u : Pivot n) :=
  A.filter fun a => s a = u

noncomputable def launchExits (A : Finset E) (s : E → Pivot n) (e : E → Exit n)
    (u : Pivot n) := (launchGroup A s u).image e

omit [NeZero n] [Fintype V] in
lemma Launch.two {A : Finset E} {s : E → Pivot n} {d : E → Bool}
    {c : E → Change V q} {w : E → V} (h : Launch A H f ω Q c w s d)
    (e : E → Exit n) (u : Pivot n) : (launchExits A s e u).card ≤ 2 := by
  refine card_image_le.trans ?_
  rw [← Fintype.card_bool, ← card_univ]
  apply card_le_card_of_injOn d (fun _ _ => mem_univ _)
  intro a ha b hb he
  obtain ⟨ha, ha'⟩ := mem_filter.mp ha
  obtain ⟨hb, hb'⟩ := mem_filter.mp hb
  exact of_not_not fun hn => (h.separate a ha b hb hn (ha'.trans hb'.symm)).1 he

end LinearArboricity.Dense.Template
