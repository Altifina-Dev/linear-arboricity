import LinearArboricity.Rounded

/-! Rounding for the two sorts of split in §9.2.3. In a stage any
permitted system of marks, followed by any choice of fragment signs,
gives the claimed bounds, with the half-valued tags decided by the signs. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

open Signs

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ}

theorem coarse (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1)
    (hi : ∀ x, ∃ z : ℤ, net (u ∘ s) (u ∘ t) f x = z) :
    ∃ z, Rounded s t u f (fun _ => 0) z := by
  obtain ⟨z,hz⟩ := split_exists s t u f hf hi 1 (by decide)
  refine ⟨z,fun e => by have := hz.range e; omega,?_,?_,?_⟩
  · intro e he
    rcases he with he | he
    · rw [hz.fixed e 0 (by simp [he]),he,Int.cast_zero]
    · rw [hz.fixed e 1 (by simp [he]),he,Int.cast_one]
  · intro v
    simpa using hz.bins v
  · intro x
    simp [hz.balance]

noncomputable def fee (s t : E → V) (u : V → W)
    (cs : List (List (Signed (E ⊕ V)))) (cuts : Signed (E ⊕ V) → Option Bool)
    (y : V ⊕ W) : ℝ :=
  charges (ends (Sum.map s u) (sink t W)) y cuts cs.flatten

theorem in_stage (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1)
    (hi : ∀ x, ∃ z : ℤ, net (u ∘ s) (u ∘ t) f x = z) :
    ∃ (g : E ⊕ V → ℤ) (cs : List (List (Signed (E ⊕ V)))),
      (∀ e, f e = 1/2 → g (.inl e) = 1) ∧
      Pieces (ends (Sum.map s u) (sink t W)) (directed (E ⊕ V)) (fractional g) cs ∧
      ∀ (cuts : Signed (E ⊕ V) → Option Bool)
        (start : List (Signed (E ⊕ V)) → Bool),
      (∀ v, fee s t u cs cuts (.inl v) = 0) →
      ∃ (z : E → ℤ) (b : E ⊕ V → Bool),
        Rounded s t u f (fun x => fee s t u cs cuts (.inr x)) z ∧
        (∀ e, f e = 1/2 → (z e = 1 ↔ b (.inl e) = true)) ∧
        (∀ a ∈ cutAll cuts start cs, b a.1.1 = a.2) := by
  obtain ⟨g,hg⟩ := split_exists (Sum.map s u) (sink t W) id (augmented s t f)
    (augmented_range hf s t) (augmented_integer hi) 2 (by decide)
  obtain ⟨cs,hcs,ha⟩ := hg.after_cuts (augmented_integer hi)
  refine ⟨g,cs,fun e he => hg.fixed (.inl e) 1 (by simp [augmented,he]),hcs,?_⟩
  intro cuts start hn
  obtain ⟨b,hb,_,hhalf,h⟩ := ha cuts start
  exact ⟨_,b,project_bits (B := fee s t u cs cuts) hg b h hn,
    fun e he => hhalf (.inl e) he,hb⟩

end LinearArboricity.Balance
