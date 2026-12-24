import LinearArboricity.CutTransferZoneConnect
import LinearArboricity.CutTransferPaths

/-! Completing any reserved choice of switches by disjoint return paths. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] [Nonempty U] {E : U → U → Prop}
    {ζ t : ℝ} {w : I → ℕ} {S : I → Finset U}

namespace Zones

variable {T : Zone ζ → Finset U}

abbrev entry (T : Zone ζ → Finset U) := T (.inr (.inr 0))
abbrev exit (T : Zone ζ → Finset U) := T (.inr (.inr 1))
abbrev left (T : Zone ζ → Finset U) := T (.inr (.inl 0))
abbrev right (T : Zone ζ → Finset U) := T (.inr (.inl 1))

theorem return_paths (a : Zones E ζ t T) (h : ArcHypotheses E ζ t) (hm : Mixing ζ)
    {A : Finset U} (ha : Aᶜ ⊆ univ.biUnion T)
    (hx : exit T ⊆ Aᶜ) (hy : entry T ⊆ Aᶜ)
    (hd : widthAt (Fintype.card U) ζ 40 ∣ A.card) :
    ∃ (k : ℕ) (Y : Fin k → Finset U) (f : ∀ j, exit T ≃ rowAt (exit T) (entry T) Y j),
      A.card = k * (exit T).card ∧ PartitionRows A (exit T) (entry T) Y ∧
      (∀ u : exit T, (f 0 u : U) = u) ∧ (∀ i ≤ k, ∀ u : exit T, E (f i u) (f (i+1) u)) ∧
      Function.Injective (fun p : exit T × Fin (k+2) ↦ (f p.2 p.1 : U)) ∧
      ∀ u : U, u ∈ A ∪ exit T ∪ entry T ↔ ∃ x : exit T, ∃ i : Fin (k+2), (f i x : U) = u := by
  have ht := h.start.matrix.time
  have h₁ : (exit T).card = widthAt (Fintype.card U) ζ 40 := a.size (.inr (.inr 1))
  have h₂ : (entry T).card = widthAt (Fintype.card U) ζ 40 := a.size (.inr (.inr 0))
  refine h.return_paths (a.small hm ha) (a.sparse hm ht ha) (a.swap.sparse hm ht ha)
    (exit T) (entry T) (h₂.trans h₁.symm) h₁.ge ?_ ?_ ?_ ?_ ?_ (h₁.symm ▸ hd)
  · rw [h₁]
    exact a.incoming (.inr (.inr 1))
  · rw [h₂]
    exact a.outgoing (.inr (.inr 0))
  · exact a.sep (.inr (.inr 1)) (.inr (.inr 0)) (by simp)
  · exact disjoint_left.mpr fun _ hu ↦ mem_compl.mp (hx hu)
  · exact disjoint_left.mpr fun _ hu ↦ mem_compl.mp (hy hu)

end Zones
end LinearArboricity.Cut
