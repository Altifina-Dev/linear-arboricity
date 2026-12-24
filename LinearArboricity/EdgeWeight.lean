import LinearArboricity.Space

/-! The two ends of a surviving real edge receive the same fractional
value. Assigned edges already have their final integral value. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

variable {F : SimpleGraph C} {ι : C → V} {X : Finset V} {n : C → ℝ} {i j : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {z u : Sym2 V → Bool}
    {α : ℝ} {w : C → ℝ} {f : Sym2 V → ℝ}

noncomputable def flag (b : Bool) : ℝ := if b then 1 else 0

def Fits (F : SimpleGraph C) (ι : C → V) (z u : Sym2 V → Bool)
    (α : ℝ) (w : C → ℝ) (f : Sym2 V → ℝ) : Prop :=
  (∀ e, 0 ≤ f e ∧ f e ≤ 1) ∧ (∀ e, z e = false → f e = flag (u e)) ∧
  ∀ i j, F.Adj i j → z (edge ι i j) → f (edge ι i j) = α - w i - w j

omit [Fintype V] [Fintype C] in
theorem Projection.weights (h : Projection H E F ι) (z u : Sym2 V → Bool)
    (he : ∀ i j, α - w i - w j ∈ Set.Icc (0:ℝ) 1) :
    ∃ f, Fits F ι z u α w f := by
  have hh (e : Sym2 V) : ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ (z e = false → t = flag (u e)) ∧
      ∀ i j, F.Adj i j → edge ι i j = e → z e → t = α - w i - w j := by
    by_cases hz : z e = false
    · exact ⟨flag (u e),by unfold flag; split <;> norm_num,fun _ => rfl,by simp [hz]⟩
    by_cases hm : e ∈ E
    · obtain ⟨i,j,hij,rfl⟩ := h.covers _ hm
      refine ⟨_,he i j,fun h => (hz h).elim,?_⟩
      intro k l hkl eq _
      rcases Sym2.eq_iff.mp eq with h' | h'
      · rw [h.unique _ _ _ _ hkl hij h'.1 h'.2,h.unique _ _ _ _ hkl.symm hij.symm h'.2 h'.1]
      · rw [h.unique _ _ _ _ hkl hij.symm h'.1 h'.2,h.unique _ _ _ _ hkl.symm hij h'.2 h'.1]
        ring
    exact ⟨0,by norm_num,fun h => (hz h).elim,fun i j he eq => (hm (eq ▸ h.belongs i j he)).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hh
  exact ⟨f,fun e => (hf e).1,fun e => (hf e).2.1,fun i j he => (hf _).2.2 i j he rfl⟩

end LinearArboricity.Splitting
