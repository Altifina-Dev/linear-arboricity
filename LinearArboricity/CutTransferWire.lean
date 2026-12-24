import LinearArboricity.CutTransferMerge

/-! Wiring the first track through every switch and each other track through one. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

variable {I U : Type*} [Fintype I] {k : ℕ} {a b : I} {p : Perm I}

abbrev Index (n : Fin k → ℕ) := Fin (k+1) ⊕ Σ i, Fin (n i)

variable {n : Fin k → ℕ} (h : ∀ i, 2 ≤ n i)

def first (i : Fin k) : Fin (n i) := ⟨0, by have := h i; omega⟩
def second (i : Fin k) : Fin (n i) := ⟨1, h i⟩

def hub : Fin (k+1) → Index n :=
  Fin.cases (.inl 0) (fun i ↦ .inr ⟨i, first h i⟩)

def exitAt (j : Fin (k+1)) : Index n :=
  if hj : j.val < k then .inr ⟨⟨j.val,hj⟩, first h _⟩ else .inl 0

def wire : Index n → Index n
  | .inl j => Fin.cases (exitAt h 0) (fun i ↦ .inr ⟨i,second h i⟩) j
  | .inr ⟨i,j⟩ =>
    if j.val = 0 then exitAt h i.succ else
    if j.val = 1 then .inl i.succ else .inr ⟨i,j⟩

theorem exitAt_last : exitAt h (Fin.last k) = .inl 0 := by simp [exitAt]

theorem exitAt_cast (i : Fin k) : exitAt h i.castSucc = .inr ⟨i,first h i⟩ := by
  simp [exitAt,i.isLt]

theorem wire_hub (i : Fin (k+1)) : wire h (hub h i) = exitAt h i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [hub, wire, first]

theorem wire_second (i : Fin k) : wire h (.inr ⟨i,second h i⟩) = .inl i.succ := by
  simp [wire,second]

theorem wire_leaf (i : Fin k) : wire h (.inl i.succ) = .inr ⟨i,second h i⟩ := by
  simp [wire]

theorem wire_rest (i : Fin k) (j : Fin (n i)) (hj : 2 ≤ j.val) :
    wire h (.inr ⟨i,j⟩) = .inr ⟨i,j⟩ := by
  simp [wire, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]

theorem wire_onto : Function.Surjective (wire h) := by
  rintro (j | ⟨i,j⟩)
  · cases j using Fin.cases with
    | zero => exact ⟨hub h (Fin.last k), (wire_hub h _).trans (exitAt_last h)⟩
    | succ i => exact ⟨.inr ⟨i,second h i⟩, wire_second h i⟩
  · rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ 2 ≤ j.val) with hj | hj | hj
    · have he : j = first h i := Fin.ext hj
      subst j
      exact ⟨hub h i.castSucc, (wire_hub h _).trans (exitAt_cast h i)⟩
    · have he : j = second h i := Fin.ext hj
      subst j
      exact ⟨.inl i.succ, wire_leaf h i⟩
    · exact ⟨_, wire_rest h i j hj⟩

theorem wire_inj : Function.Injective (wire h) :=
  Finite.injective_iff_surjective.mpr (wire_onto h)

end LinearArboricity.Cut.Router
