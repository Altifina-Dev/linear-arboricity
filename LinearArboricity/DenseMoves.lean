import LinearArboricity.DenseArrowPairs

/-! The directed requests after replacement and insertion of triangles.
Every pair has exactly the same two colors, in either order. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

structure Change (V : Type u) (q : ℕ) where
  vertex : V
  fromColor : Fin q
  toColor : Fin q

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ}
    {L : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {μ δ : ℝ} {ω : Placement n} {P : Finset (Cell n)}

def SamePair (a b : Change V q) : Prop :=
  (a.fromColor = b.fromColor ∧ a.toColor = b.toColor) ∨
    (a.fromColor = b.toColor ∧ a.toColor = b.fromColor)

omit [Fintype V] in
lemma SamePair.symm {a b : Change V q} (h : SamePair a b) : SamePair b a :=
  h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩)

open Polygon

namespace Plan

variable (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
  (z : Triple (Requests L r) → Label n)

noncomputable def changeAt : Arrow (Requests L r) → Change V q
  | .inl (e, false, false) => ⟨e.1, source e, D.color e⟩
  | .inl (e, false, true) => ⟨e.1, D.color e, B.dest e⟩
  | .inl (e, true, false) =>
    ⟨f.place 0 (z (.inl e)), D.cycle.color e, D.color e⟩
  | .inl (e, true, true) =>
    ⟨f.place 0 (z (.inl (D.cycle.next e))), D.color e, D.cycle.color (D.cycle.next e)⟩
  | .inr a => ⟨f.place 0 (z a.1), D.color a.2, D.color (finish D.cycle.next R a)⟩

lemma pair_side (e : Requests L r) (d : Bool) :
    SamePair (D.changeAt R z (.inl (e, false, d)))
      (D.changeAt R z (.inl (e, true, D.cycle.partnerBit e d))) := by
  have hh := D.cycle.endpoint B.distinct e d
  cases h : D.cycle.partnerBit e d <;> rw [h] at hh <;> cases d <;>
    simp [SamePair, changeAt, CycleForm.side] at hh ⊢ <;> grind

lemma matches_pair {a b : Arrow (Requests L r)} (h : D.cycle.Matches R a b) :
    SamePair (D.changeAt R z a) (D.changeAt R z b) := by
  rcases a with ⟨e, k, d⟩ | e <;> rcases b with ⟨e', k', d'⟩ | e'
  · obtain ⟨he, hk, hd⟩ := h
    subst e' k' d'
    cases k
    · exact D.pair_side R z _ _
    · have hh := (D.pair_side R z e (D.cycle.partnerBit e d)).symm
      rw [D.cycle.partnerBit_twice] at hh
      exact hh
  · contradiction
  · contradiction
  · rcases h.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact .inl ⟨congrArg D.color hx.symm, congrArg D.color hy.symm⟩
    · exact .inr ⟨congrArg D.color hy.symm, congrArg D.color hx.symm⟩

lemma different_batches {a : Arrow (Requests L r)} (ha : a ∈ arrows D.polygons) :
    ((f.placed ω).inks (D.changeAt R z a).fromColor).1 ≠
      ((f.placed ω).inks (D.changeAt R z a).toColor).1 := by
  rcases a with ⟨e, k, d⟩ | ⟨e | t, u⟩
  · cases k <;> cases d <;> simp only [changeAt, D.inks]
    · exact (D.distinct.avoids e).1.symm
    · exact (D.distinct.avoids e).2
    · exact (D.left_avoids e).symm
    · exact D.right_avoids e
  · have he : u = e := mem_arrows.mp ha
    subst u
    simp only [changeAt, D.inks, finish]
    simpa only [Equiv.apply_symm_apply] using (D.distinct.sides (D.cycle.next.symm e)).symm
  · have hh : t ∈ D.polygons ∧ u ∈ t := mem_arrows.mp ha
    simp only [changeAt, D.inks, finish]
    exact fun h => (R.cyclic t hh.1).moves u hh.2 (D.distinct.faces t hh.1
      ((R.cyclic t hh.1).inside u hh.2) hh.2 h.symm)

theorem pairs :
    ∃ p, PairsOn (arrows D.polygons) p ∧ ∀ a ∈ arrows D.polygons,
      SamePair (D.changeAt R z a) (D.changeAt R z (p a)) := by
  obtain ⟨p, hp, hh⟩ := D.cycle.pairing D.triangles R
  exact ⟨p, hp, fun a ha => D.matches_pair R z (hh a ha)⟩

end Plan

end LinearArboricity.Dense.Template
