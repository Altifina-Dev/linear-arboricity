import LinearArboricity.DenseOrigins

/-! No added request uses a strand through the starting point of an
original request. The strands of the added requests are distinct as
batch-labeled cells. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

open Polygon

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ}
    {L : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {μ δ : ℝ} {ω : Placement n} {P Q : Finset (Cell n)}

namespace Plan

variable (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
  (z : Triple (Requests L r) → Label n)

noncomputable def startCell (a : Arrow (Requests L r)) :=
  owner f ω (D.changeAt R z a).vertex (D.changeAt R z a).fromColor

lemma start_extra (e : Requests L r) :
    D.startCell R z (extra e) = D.cell e := by
  change owner f ω e.1 (f.paint ω (D.batch e) (D.label e)) = _
  rw [owner_paint]
  rfl

lemma start_aux (a : Arrow (Requests L r)) (t : Triple (Requests L r))
    (h : (D.changeAt R z a).vertex = f.place 0 (z t)) :
    D.startCell R z a = reserved ω (z t) (D.atInk R z a) := by
  rw [startCell, h, ← owner_site, atInk, Equiv.symm_apply_apply]

variable {D R z} {a b : Arrow (Requests L r)}

lemma FromTriple.fresh (ha : D.FromTriple R z a) (hs : Sites D Q z) :
    D.startCell R z a ∈ Q \ D.marks := by
  obtain ⟨t, ht, hi, hv, _⟩ := ha
  rw [D.start_aux R z a t hv]
  exact hs.fresh t ht _ hi

lemma FromTriple.injective (ha : D.FromTriple R z a) (hb : D.FromTriple R z b)
    (hs : Sites D Q z) (hc : D.startCell R z a = D.startCell R z b)
    (hi : (D.changeAt R z a).fromColor = (D.changeAt R z b).fromColor) : a = b := by
  obtain ⟨t, ht, h1, hv, hd⟩ := ha
  obtain ⟨u, hu, h2, hw, he⟩ := hb
  rw [D.start_aux R z a t hv, D.start_aux R z b u hw] at hc
  have ht' := hs.separate t ht u hu _ h1 _ h2 hc
  subst u
  have hh : D.atInk R z a = D.atInk R z b := congrArg (f.placed ω).inks hi
  rw [hh, he] at hd
  exact Option.some.inj hd.symm

lemma start_in_layers (hl : Located f L r) (ha : a ∈ arrows D.polygons) :
    (D.changeAt R z a).vertex ∈ f.layers := by
  rcases D.classify R z ha with ⟨e, rfl⟩ | ⟨e, rfl⟩ | hh
  · exact hl e
  · exact hl e
  · obtain ⟨t, _, _, hv, _⟩ := hh
    rw [hv]
    exact f.place_mem _ _

lemma fresh_start (hs : Sites D Q z) (ha : a ∈ arrows D.polygons)
    (hn : ¬∃ e, a = retained e) : D.startCell R z a ∈ Q \ P := by
  rcases (D.classify R z ha).resolve_left hn with ⟨e, rfl⟩ | hh
  · rw [D.start_extra]
    exact sdiff_subset_sdiff hs.extends_marks (Subset.refl _) (D.chosen.fresh e)
  · exact sdiff_subset_sdiff (Subset.refl _) D.chosen.extends_marks (hh.fresh hs)

lemma fresh_injective (hs : Sites D Q z) (ha : a ∈ arrows D.polygons)
    (hb : b ∈ arrows D.polygons) (han : ¬∃ e, a = retained e) (hbn : ¬∃ e, b = retained e)
    (hc : D.startCell R z a = D.startCell R z b)
    (hi : (D.changeAt R z a).fromColor = (D.changeAt R z b).fromColor) : a = b := by
  rcases (D.classify R z ha).resolve_left han with ⟨e, rfl⟩ | hh <;>
    rcases (D.classify R z hb).resolve_left hbn with ⟨e', rfl⟩ | hh'
  · rw [D.start_extra, D.start_extra] at hc
    exact congrArg extra (D.chosen.separate hc)
  · rw [D.start_extra] at hc
    exact False.elim ((mem_sdiff.mp (hh'.fresh hs)).2
      (hc ▸ (mem_sdiff.mp (D.chosen.fresh e)).1))
  · rw [D.start_extra] at hc
    exact False.elim ((mem_sdiff.mp (hh.fresh hs)).2
      (hc.symm ▸ (mem_sdiff.mp (D.chosen.fresh e')).1))
  · exact hh.injective hh' hs hc hi

end Plan

end LinearArboricity.Dense.Template
