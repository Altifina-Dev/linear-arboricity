import LinearArboricity.DivideEdges

/-! Fractional values of actual edges, in the form needed for
rounding a collection of arcs. -/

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

omit [Fintype V] in
theorem Fits.sum_assigned (h : Fits F ι z u α w f) (i : C) :
    ∑ e ∈ assigned (atCopy F ι) z i, f e = hits (assigned (atCopy F ι) z i) u true := by
  apply Eq.trans (b := ∑ e ∈ assigned (atCopy F ι) z i, flag (u e))
  · exact sum_congr rfl fun e he => h.2.1 e (mem_filter.mp he).2
  simp only [flag,hits,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

omit [Fintype V] in
theorem Fits.sum_flexible (h : Fits F ι z u α w f) (i : C) (B : Finset ↥P) :
    ∑ j ∈ (kept F ι z B).neighborFinset i, f (edge ι i j) =
      ∑ j ∈ (kept F ι z B).neighborFinset i, (α - w i - w j) := by
  apply sum_congr rfl
  intro j hj
  obtain ⟨he,hz,_⟩ := kept_adj.mp ((mem_neighborFinset _ _ _).mp hj)
  exact h.2.2 i j he hz

structure Values (F : SimpleGraph C) (ι : C → V) (B : Finset ↥P)
    (n : C → ℝ) (α : ℝ) (f : Sym2 V → ℝ) (t : C → ℝ) : Prop where
  range : ∀ e, 0 ≤ f e ∧ f e ≤ 1
  stub : ∀ i, 0 ≤ t i ∧ t i ≤ 1
  exact_sum : ∀ i, (∑ e ∈ live F ι B i, f e) + (n i - (live F ι B i).card) * t i = α * n i

omit [Fintype V] in
theorem Projection.values (h : Projection H E F ι)
    (hz : ∀ e ∈ E, e ∈ B.image Subtype.val → z e = true)
    (hc : Correct (kept F ι z B) n (flex n (atCopy F ι) z)
      (fun i => hits (assigned (atCopy F ι) z i) u true) α w) :
    ∃ f t, Values F ι B n α f t ∧ ∀ e, z e = false → f e = flag (u e) := by
  obtain ⟨f,hf⟩ := h.weights z u hc.edge
  refine ⟨f,fun i => α - w i,⟨hf.1,hc.stub,?_⟩,hf.2.1⟩
  intro i
  rw [h.divide hz,h.stubs hz,h.sum_kept,hf.sum_assigned,hf.sum_flexible]
  linarith only [hc.total i]

end LinearArboricity.Splitting
