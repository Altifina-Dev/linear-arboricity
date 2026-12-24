import LinearArboricity.DenseOwner

/-! Location and identity of the newly requested edges. Within any one
triple an outgoing color determines a unique directed request. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

open Polygon

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ}
    {L : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {μ δ : ℝ} {ω : Placement n} {P : Finset (Cell n)}

abbrev retained {E : Type*} (e : E) : Arrow E := .inl (e, false, false)
abbrev extra {E : Type*} (e : E) : Arrow E := .inl (e, false, true)

namespace Plan

variable (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
  (z : Triple (Requests L r) → Label n)

noncomputable def decode (t : Triple (Requests L r)) (i : Ink n) :
    Option (Arrow (Requests L r)) :=
  match t with
  | .inl e =>
    if i = D.base e then some (.inl (e, true, false))
    else if i = D.aux e then some (.inr (.inl e, e))
    else some (.inl (D.cycle.next.symm e, true, true))
  | .inr t =>
    if h : ∃ e ∈ t, D.aux e = i then some (.inr (.inr t, h.choose)) else none

lemma decode_face {t} (ht : t ∈ D.polygons) {e} (he : e ∈ t) :
    D.decode (.inr t) (D.aux e) = some (.inr (.inr t, e)) := by
  have hh : ∃ u ∈ t, D.aux u = D.aux e := ⟨e, he, rfl⟩
  have hu : hh.choose = e :=
    D.distinct.faces _ ht hh.choose_spec.1 he (congrArg Prod.fst hh.choose_spec.2)
  rw [decode, dif_pos hh, hu]

lemma decode_side (e : Requests L r) :
    D.decode (.inl (D.cycle.next e)) (D.aux e) = some (.inl (e, true, true)) := by
  have h1 : D.aux e ≠ D.base (D.cycle.next e) := fun h => D.right_avoids e (congrArg Prod.fst h)
  have h2 : D.aux e ≠ D.aux (D.cycle.next e) := fun h => D.adjacent e (congrArg Prod.fst h)
  rw [decode, if_neg h1, if_neg h2, Equiv.symm_apply_apply]

noncomputable def atInk (a : Arrow (Requests L r)) :=
  (f.placed ω).inks (D.changeAt R z a).fromColor

def FromTriple (a : Arrow (Requests L r)) : Prop :=
  ∃ t ∈ D.triples, D.atInk R z a ∈ D.corners t ∧
    (D.changeAt R z a).vertex = f.place 0 (z t) ∧ D.decode t (D.atInk R z a) = some a

theorem classify {a : Arrow (Requests L r)} (ha : a ∈ arrows D.polygons) :
    (∃ e, a = retained e) ∨ (∃ e, a = extra e) ∨ D.FromTriple R z a := by
  rcases a with ⟨e, k, d⟩ | ⟨e | t, u⟩
  · cases k <;> cases d
    · exact .inl ⟨e, rfl⟩
    · exact .inr (.inl ⟨e, rfl⟩)
    · refine .inr (.inr ⟨.inl e, D.left_mem _, ?_, rfl, ?_⟩)
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl)))
      · exact (show D.decode (.inl e) (D.base e) = _ by rw [decode, if_pos rfl])
    · refine .inr (.inr ⟨.inl (D.cycle.next e), D.left_mem _, ?_, rfl, ?_⟩)
      · rw [atInk, changeAt, D.inks, corners, Equiv.symm_apply_apply]
        exact mem_insert_self _ _
      · simp only [atInk, changeAt, D.inks]
        exact D.decode_side e
  · have hh : u = e := mem_arrows.mp ha
    subst u
    refine .inr (.inr ⟨.inl e, D.left_mem _, ?_, rfl, ?_⟩)
    · simp only [atInk, changeAt, D.inks, corners]
      exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_singleton.mpr rfl))))
    · have h1 : D.aux e ≠ D.base e := fun h => D.left_avoids e (congrArg Prod.fst h)
      simp only [atInk, changeAt, D.inks]
      change D.decode (.inl e) (D.aux e) = _
      rw [decode, if_neg h1, if_pos rfl]
  · have hh : t ∈ D.polygons ∧ u ∈ t := mem_arrows.mp ha
    refine .inr (.inr ⟨.inr t, (D.right_mem _).mpr hh.1, ?_, rfl, ?_⟩)
    · simp only [atInk, changeAt, D.inks, corners]
      exact mem_image_of_mem D.aux hh.2
    · simp only [atInk, changeAt, D.inks]
      exact D.decode_face hh.1 hh.2

end Plan

end LinearArboricity.Dense.Template
