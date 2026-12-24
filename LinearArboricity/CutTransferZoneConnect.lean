import LinearArboricity.CutTransferZoneDegrees
import LinearArboricity.CutTransferConnection

/-! Disjoint connections on the actual reserved sets of §11. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] [Nonempty U] {E : U → U → Prop}
    {ζ t : ℝ} {w : I → ℕ} {S : I → Finset U}

namespace Zones

variable {T : Zone ζ → Finset U} {x y : I → U}

noncomputable def connections (T : Zone ζ → Finset U) : List (Finset U) :=
  List.ofFn fun i ↦ T (.inl i)

theorem connect (a : Zones E ζ t T) (h : ArcHypotheses E ζ t) (hm : Mixing ζ)
    (he : Ends (ends T) x y) (L : I → List (Finset U))
    (hl : ∀ i, L i = connections T ∨ L i = (connections T).dropLast) :
    ∃ P : I → List U, Complete E x y L P := by
  let D := univ.image fun i ↦ T (.inl i)
  let n := widthAt (Fintype.card U) ζ 15
  have hc : ∀ A ∈ D, A.card = n := by
    intro A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    exact a.size (.inl i)
  have hc' : n ≤ Fintype.card U := by
    have hp := hm.pos
    have hh : 0 < ⌈ζ^3⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have hi := a.size (.inl ⟨0,hh⟩)
    exact hi.ge.trans (card_le_univ _)
  have hd : ∀ A ∈ D, Disjoint (ends T) A := by
    intro A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    refine disjoint_left.mpr fun u hu hv ↦ ?_
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hu
    exact disjoint_left.mp (a.sep (.inr j) (.inl i) (by simp)) hj hv
  have hh : (connections T).length = ⌈ζ^3⌉₊ := List.length_ofFn
  have ha : Admissible D ζ (connections T) := by
    refine ⟨?_, by omega, hh.le, List.pairwise_ofFn.mpr ?_⟩
    · intro A hA
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
      exact mem_image_of_mem _ (mem_univ i)
    · intro i j hij
      exact a.sep _ _ (fun h ↦ hij.ne (Sum.inl.inj h))
  have hb : Admissible D ζ (connections T).dropLast := by
    refine ⟨fun A hA ↦ ha.rows _ (List.dropLast_subset _ hA), ?_, ?_,
      ha.distinct.sublist (List.dropLast_sublist _)⟩ <;> rw [List.length_dropLast] <;> omega
  have ht := h.start.matrix.time
  refine h.connect hm le_rfl hc' hc ?_ ?_ hd (a.few hm ht) (a.swap.few hm ht) he ha hb L hl
  · intro A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    exact a.incoming (.inl i)
  · intro A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    exact a.outgoing (.inl i)

end Zones
end LinearArboricity.Cut
