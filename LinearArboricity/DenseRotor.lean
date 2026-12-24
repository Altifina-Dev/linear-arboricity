import LinearArboricity.DenseSites

/-! Orient each triangle cyclically. The two sides of a digon remain
distinct even though there is no triangular face between them. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template.Polygon

variable {E : Type*} {π : Equiv.Perm E} {A : Finset (Finset E)}
  {t : Finset E} {x y : E}

structure CycleThree (t : Finset E) (g : E → E) : Prop where
  inside : ∀ x ∈ t, g x ∈ t
  moves : ∀ x ∈ t, g x ≠ x
  bij : Set.InjOn g t
  sides : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (g x = y ∨ g y = x) ∧ ¬(g x = y ∧ g y = x)

lemma cycle_three (ht : t.card = 3) : ∃ g, CycleThree t g := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp ht
  let g := fun u => if u = x then y else if u = y then z else x
  have hx : g x = y := by simp [g]
  have hy : g y = z := by simp [g, hxy.symm]
  have hz : g z = x := by simp [g, hxz.symm, hyz.symm]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simp [hx, hy, hz]
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> grind
  · simp only [Set.InjOn, mem_coe, mem_insert, mem_singleton]
    grind
  · simp only [mem_insert, mem_singleton]
    grind

structure Rotor (A : Finset (Finset E)) where
  turn : Finset E → E → E
  cyclic : ∀ t ∈ A, CycleThree t (turn t)

lemma rotor_exists (h : Triangulates π A) : Nonempty (Rotor A) := by
  have ht (t : Finset E) : ∃ g, t ∈ A → CycleThree t g := by
    by_cases hm : t ∈ A
    · obtain ⟨g, hg⟩ := cycle_three (h.triangles t hm)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨id, fun hh => False.elim (hm hh)⟩
  choose g hg using ht
  exact ⟨⟨g, hg⟩⟩

noncomputable def support (π : Equiv.Perm E) (A : Finset (Finset E)) (x y : E) :
    Finset (Triple E) :=
  ((if π x = y then {Sum.inl y} else ∅) ∪ (if π y = x then {Sum.inl x} else ∅)) ∪
    (common A x y).image Sum.inr

lemma support_left (π : Equiv.Perm E) (A : Finset (Finset E)) (x y z : E) :
    Sum.inl z ∈ support π A x y ↔ (π x = y ∧ z = y) ∨ (π y = x ∧ z = x) := by
  unfold support
  split_ifs <;> simp_all
  exact or_comm

lemma support_right (π : Equiv.Perm E) (A : Finset (Finset E)) (x y : E) (t : Finset E) :
    Sum.inr t ∈ support π A x y ↔ t ∈ A ∧ x ∈ t ∧ y ∈ t := by
  unfold support
  split_ifs <;> simp [faces, common, and_assoc]

lemma support_card (π : Equiv.Perm E) (A : Finset (Finset E)) (h : x ≠ y) :
    (support π A x y).card = border π x y + (common A x y).card := by
  have hi : Function.Injective (Sum.inr : Finset E → Triple E) := Sum.inr_injective
  unfold support border
  split_ifs <;> simp [hi, card_image_of_injective, h] <;> omega

end LinearArboricity.Dense.Template.Polygon
