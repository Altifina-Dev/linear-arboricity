import LinearArboricity.CutTransferRoutes
import LinearArboricity.CutTransferDirectedMix
import LinearArboricity.CutTransferEndpoints

/-! Disjoint directed paths with prescribed endpoints and prescribed internal layers. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] {E : U → U → Prop} {S : Finset U}
    {ζ t : ℝ} {D : Finset (Finset U)} {n : ℕ} {x y : I → U}
    {A B : List (Finset U)}

structure Ends (S : Finset U) (x y : I → U) : Prop where
  start : Function.Injective x
  finish : Function.Injective y
  sep : ∀ i j, x i ≠ y j
  left : ∀ i, x i ∈ S
  right : ∀ i, y i ∈ S

def Complete (E : U → U → Prop) (x y : I → U) (L : I → List (Finset U))
    (P : I → List U) :=
  (∀ i, P i ∈ routes (L i) ∧ (x i :: (P i ++ [y i])).Nodup ∧
    (x i :: (P i ++ [y i])).IsChain E) ∧
  ∀ i j, i ≠ j → Disjoint (x i :: (P i ++ [y i])).toFinset (x j :: (P j ++ [y j])).toFinset

omit [Fintype U] [Fintype I] in
theorem Ends.complete (a : Ends S x y) (hd : ∀ T ∈ D, Disjoint S T)
    {L : I → List (Finset U)} (hl : ∀ i, ∀ T ∈ L i, T ∈ D)
    {P : I → List U} (hp : ∀ i, P i ∈ routes (L i) ∧ (P i).Nodup ∧
      (x i :: (P i ++ [y i])).IsChain E)
    (hq : ∀ i j, i ≠ j → Disjoint (P i).toFinset (P j).toFinset) :
    Complete E x y L P := by
  have he (i : I) (u) (hu : u ∈ S) : u ∉ P i := by
    intro h
    obtain ⟨T, ht, hv⟩ := route_vertex (hp i).1 h
    exact disjoint_left.mp (hd T (hl i T ht)) hu hv
  constructor
  · intro i
    refine ⟨(hp i).1, List.nodup_cons.mpr ⟨?_, ?_⟩, (hp i).2.2⟩
    · simp [he i _ (a.left i), a.sep i i]
    · rw [List.nodup_append]
      refine ⟨(hp i).2.1, by simp, fun u hu v hv huv ↦ ?_⟩
      simp only [List.mem_singleton] at hv
      exact he i _ (a.right i) ((huv.trans hv) ▸ hu)
  · intro i j hij
    refine disjoint_left.mpr fun u hu hv ↦ ?_
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | hu | rfl
    · exact hv.elim (fun h ↦ hij (a.start h)) (fun h ↦ h.elim
        (he j _ (a.left i)) (a.sep i j))
    · rcases hv with rfl | hv | rfl
      · exact he i _ (a.left j) hu
      · exact disjoint_left.mp (hq i j hij) (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr hv)
      · exact he i _ (a.right j) hu
    · exact hv.elim (fun h ↦ a.sep j i h.symm) (fun h ↦ h.elim
        (he j _ (a.right i)) (fun h ↦ hij (a.finish h)))


end LinearArboricity.Cut
