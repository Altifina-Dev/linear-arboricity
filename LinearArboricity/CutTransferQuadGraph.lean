import LinearArboricity.CutTransferPack

/-! The symmetric graph underlying the directed arcs between switch layers. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Quad

variable {U : Type*} {R : U → U → Prop} {S A B D H : Finset U} {c : U → Bool}
    {d k r : ℕ} {u v x y : U}

def both (E : U → U → Prop) (A B : Finset U) (x y : U) :=
  x ∈ A ∧ y ∈ B ∧ E x y ∨ x ∈ B ∧ y ∈ A ∧ E y x

theorem both_symm (E : U → U → Prop) (A B : Finset U) (x y) :
    both E A B x y → both E A B y x := by unfold both; tauto

theorem both_color (E : U → U → Prop) (hd : Disjoint A B) (x y) :
    both E A B x y → decide (x ∈ A) ≠ decide (y ∈ A) := by
  rintro (⟨hx,hy,_⟩ | ⟨hx,hy,_⟩)
  · have hh : y ∉ A := fun h ↦ disjoint_left.mp hd h hy
    simp [hx,hh]
  · have hh : x ∉ A := fun h ↦ disjoint_left.mp hd h hx
    simp [hy,hh]

theorem both_degrees {E : U → U → Prop} {δ ε : ℝ} (hd : Disjoint A B)
    (ht : 0 < δ) (he : ε ≤ 1/2) (ha : Incoming E A δ ε)
    (hb : Incoming (fun v u ↦ E u v) B δ ε) (x : U) (hx : x ∈ A ∪ B) :
    δ/2 ≤ (((A ∪ B).filter (both E A B x)).card : ℝ) ∧
    (((A ∪ B).filter (both E A B x)).card : ℝ) ≤ 2*δ := by
  have hh : δ*(1-ε) ≤ (((A ∪ B).filter (both E A B x)).card : ℝ) ∧
      (((A ∪ B).filter (both E A B x)).card : ℝ) ≤ δ*(1+ε) := by
    rcases mem_union.mp hx with hx | hx
    · have hnx : x ∉ B := fun h ↦ disjoint_left.mp hd hx h
      rw [show (A ∪ B).filter (both E A B x) = B.filter (fun y ↦ E x y) from by
        ext y; simp [both,hx,hnx]; tauto]
      exact hb x
    · have hnx : x ∉ A := fun h ↦ disjoint_left.mp hd h hx
      rw [show (A ∪ B).filter (both E A B x) = A.filter (fun y ↦ E y x) from by
        ext y; simp [both,hx,hnx]; tauto]
      exact ha x
  constructor <;> linarith only [hh.1, hh.2, ht, mul_le_mul_of_nonneg_left he ht.le]

end LinearArboricity.Cut.Quad
