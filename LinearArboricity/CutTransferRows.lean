import LinearArboricity.CutTransferTracks

/-! Distinctness and coverage of the directed paths obtained from a partition. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} {k : ℕ} {B C A : Finset U} {T : Fin k → Finset U}

structure PartitionRows (A B C : Finset U) (T : Fin k → Finset U) : Prop where
  ends : Disjoint B C
  start : Disjoint B A
  finish : Disjoint C A
  inside : ∀ i, T i ⊆ A
  cover : ∀ u ∈ A, ∃! i, u ∈ T i

namespace PartitionRows

variable (h : PartitionRows A B C T)
include h

theorem ordered {i j : ℕ} (hj : j ≤ k+1) (hi : i < j) :
    Disjoint (rowAt B C T i) (rowAt B C T j) := by
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero =>
      rw [rowAt, rowAt]
      split
      · exact h.start.mono_right (h.inside _)
      · exact h.ends
    | succ i =>
      have h₁ : i < k := by omega
      rw [rowAt, dif_pos h₁, rowAt]
      split
      · rename_i h₂
        refine disjoint_left.mpr fun u hu hv ↦ ?_
        have hh := (h.cover u (h.inside _ hu)).unique hu hv
        have hej : i = j := congrArg Fin.val hh
        omega
      · exact h.finish.symm.mono_left (h.inside _)

theorem distinct (f : ∀ j, B ≃ rowAt B C T j) :
    Function.Injective (fun p : B × Fin (k+2) ↦ (f p.2 p.1 : U)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  change (f i x : U) = (f j y : U) at he
  have hh : i = j := by
    rcases lt_trichotomy i.val j.val with hl | hl | hl
    · exact False.elim (disjoint_left.mp (h.ordered (Nat.le_of_lt_succ j.isLt) hl)
        (f i x).property (he.symm ▸ (f j y).property))
    · exact Fin.ext hl
    · exact False.elim (disjoint_left.mp (h.ordered (Nat.le_of_lt_succ i.isLt) hl)
        (f j y).property (he ▸ (f i x).property))
  subst j
  have hxy := (f i).injective (Subtype.ext he)
  rw [hxy]

theorem covered (f : ∀ j, B ≃ rowAt B C T j) (u : U) :
    u ∈ A ∪ B ∪ C ↔ ∃ x : B, ∃ i : Fin (k+2), (f i x : U) = u := by
  have hh (i : ℕ) (hi : i < k+2) (hu : u ∈ rowAt B C T i) :
      ∃ x : B, ∃ j : Fin (k+2), (f j x : U) = u :=
    ⟨(f i).symm ⟨u,hu⟩, ⟨i,hi⟩, by simp⟩
  simp only [mem_union]
  constructor
  · rintro ((hu | hu) | hu)
    · obtain ⟨i, hi, _⟩ := h.cover u hu
      exact hh (i+1) (by omega) (by simpa [rowAt, i.isLt] using hi)
    · exact hh 0 (by omega) hu
    · exact hh (k+1) (by omega) (by simpa [rowAt] using hu)
  · rintro ⟨x, i, rfl⟩
    have hu := (f i x).property
    generalize (f i x : U) = v at hu ⊢
    generalize i.val = l at hu
    cases l with
    | zero => exact Or.inl (Or.inr hu)
    | succ j =>
      rw [rowAt] at hu
      split at hu
      · exact Or.inl (Or.inl (h.inside _ hu))
      · exact Or.inr hu

end PartitionRows
end LinearArboricity.Cut
