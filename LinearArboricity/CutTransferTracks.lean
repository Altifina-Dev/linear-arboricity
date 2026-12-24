import LinearArboricity.CutTransferTemplates

/-! Composition of the perfect matchings between successive return layers. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} {k : ℕ} {E : U → U → Prop} {B C : Finset U}
    {T : Fin k → Finset U}

def rowAt (B C : Finset U) (T : Fin k → Finset U) : ℕ → Finset U
  | 0 => B
  | i+1 => if hi : i < k then T ⟨i, hi⟩ else C

theorem tracks
    (links : ∀ X Y : Finset U, (X = B ∨ ∃ i, X = T i) → (Y = C ∨ ∃ i, Y = T i) →
      ∃ f : X ≃ Y, ∀ u : X, E u (f u)) :
    ∃ f : ∀ j, B ≃ rowAt B C T j, (∀ u : B, (f 0 u : U) = u) ∧
      ∀ i ≤ k, ∀ u : B, E (f i u) (f (i+1) u) := by
  let L := rowAt B C T
  have hh (i : ℕ) : ∃ g : L i ≃ L (i+1), i ≤ k → ∀ u : L i, E u (g u) := by
    by_cases hi : i ≤ k
    · have ha : L i = B ∨ ∃ j, L i = T j := by
        cases i with
        | zero => exact Or.inl rfl
        | succ i =>
          have hl : i < k := hi
          exact Or.inr ⟨⟨i,hl⟩, by simp [L, rowAt, hl]⟩
      have hb : L (i+1) = C ∨ ∃ j, L (i+1) = T j := by
        by_cases hl : i < k
        · exact Or.inr ⟨⟨i,hl⟩, by simp [L, rowAt, hl]⟩
        · exact Or.inl (by simp [L, rowAt, hl])
      obtain ⟨g, hg⟩ := links _ _ ha hb
      exact ⟨g, fun _ ↦ hg⟩
    · have he : L i = L (i+1) := by
        cases i with
        | zero => omega
        | succ i =>
          have hn : ¬ i < k := by omega
          simp [L, rowAt, hn, show ¬ i+1 < k by omega]
      exact ⟨Equiv.cast (congrArg (fun S : Finset U ↦ ↥S) he), fun h ↦ False.elim (hi h)⟩
  choose g hg using hh
  let f : ∀ j, B ≃ L j := Nat.rec (motive := fun j ↦ B ≃ L j) (Equiv.refl B)
    (fun j e ↦ e.trans (g j))
  exact ⟨f, fun _ ↦ rfl, fun i hi u ↦ hg i hi (f i u)⟩

end LinearArboricity.Cut
