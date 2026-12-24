import LinearArboricity.DenseTriples

/-! The two kinds of additional triples in §5.3. We use one at each
corner of the request cycle and one for each triangle in its polygon. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

abbrev Triple (E : Type*) := E ⊕ Finset E

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ}
    {L : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {μ δ : ℝ} {ω : Placement n} {P : Finset (Cell n)}

namespace Plan

variable (D : Plan f ω P B m μ δ)

noncomputable def triples : Finset (Triple (Requests L r)) :=
  univ.image Sum.inl ∪ D.polygons.image Sum.inr

noncomputable def base (e : Requests L r) : Ink n := (f.placed ω).inks (D.cycle.color e)
noncomputable def aux (e : Requests L r) : Ink n := (D.batch e, D.label e)

noncomputable def corners : Triple (Requests L r) → Finset (Ink n)
  | .inl e => {D.aux (D.cycle.next.symm e), D.base e, D.aux e}
  | .inr t => t.image D.aux

@[simp] lemma left_mem (e : Requests L r) : Sum.inl e ∈ D.triples := by
  exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))

@[simp] lemma right_mem (t : Finset (Requests L r)) :
    Sum.inr t ∈ D.triples ↔ t ∈ D.polygons := by simp [triples]

lemma left_avoids (e : Requests L r) : (D.aux e).1 ≠ (D.base e).1 := by
  unfold base
  rcases D.cycle.covers e with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact (D.distinct.avoids e).1
  · exact (D.distinct.avoids e).2

lemma right_avoids (e : Requests L r) : (D.aux e).1 ≠ (D.base (D.cycle.next e)).1 := by
  unfold base
  rcases D.cycle.covers e with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
  · exact (D.distinct.avoids e).2
  · exact (D.distinct.avoids e).1

lemma adjacent (e : Requests L r) : (D.aux e).1 ≠ (D.aux (D.cycle.next e)).1 :=
  D.distinct.sides e

lemma corner_inj (t) (ht : t ∈ D.triples) : Set.InjOn (fun i : Ink n => i.1) (D.corners t) := by
  cases t with
  | inl e =>
    obtain ⟨u, rfl⟩ := D.cycle.next.surjective e
    have h1 := D.right_avoids u
    have h2 := D.left_avoids (D.cycle.next u)
    have h3 := D.adjacent u
    simp only [corners, Equiv.symm_apply_apply, Set.InjOn, Finset.mem_coe, mem_insert,
      mem_singleton]
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) h <;>
      first | rfl | contradiction | (symm at h; contradiction)
  | inr t =>
    have hh := D.distinct.faces t ((D.right_mem t).mp ht)
    intro a ha b hb he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact congrArg D.aux (hh hx hy he)

lemma corners_card (t) (ht : t ∈ D.triples) : (D.corners t).card = 3 := by
  cases t with
  | inl e =>
    obtain ⟨u, rfl⟩ := D.cycle.next.surjective e
    have h1 : D.aux u ≠ D.base (D.cycle.next u) :=
      fun h => D.right_avoids u (congrArg Prod.fst h)
    have h2 : D.base (D.cycle.next u) ≠ D.aux (D.cycle.next u) :=
      fun h => D.left_avoids _ (congrArg Prod.fst h.symm)
    have h3 : D.aux u ≠ D.aux (D.cycle.next u) := fun h => D.adjacent u (congrArg Prod.fst h)
    simp [corners, h1, h2, h3]
  | inr t =>
    have hm := (D.right_mem t).mp ht
    rw [corners, card_image_iff.mpr, D.triangles.triangles t hm]
    intro a ha b hb he
    exact D.distinct.faces t hm ha hb (congrArg Prod.fst he)

open Polygon

lemma faces_mem {E : Type*} {A : Finset (Finset E)} {t : Finset E} {x : E}
    (ht : t ∈ A) (hx : x ∈ t) : t ∈ faces A x := mem_filter.mpr ⟨ht, hx⟩

lemma total_triples : D.triples.card ≤ 4 * Fintype.card (Requests L r) := by
  have hh : D.polygons ⊆ univ.biUnion (faces D.polygons) := by
    intro t ht
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < t.card by rw [D.triangles.triangles t ht]; decide)
    exact mem_biUnion.mpr ⟨x, mem_univ _, faces_mem ht hx⟩
  have hc : D.polygons.card ≤ (univ : Finset (Requests L r)).card * 3 :=
    (card_le_card hh).trans (card_biUnion_le_card_mul _ _ _
      (fun x _ => D.triangles.few x))
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_univ] at hc ⊢
  omega

end Plan

end LinearArboricity.Dense.Template
