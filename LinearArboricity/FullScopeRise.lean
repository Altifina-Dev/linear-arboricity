import LinearArboricity.FullScopeCost

/-! Composition of the side estimates for two consecutive levels. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Outlet

universe u

variable {V J W A : Type u} [Fintype W] [Fintype J] [Fintype V] [Fintype A]
    {I : Type*} [Fintype I] {tags : J → W → V → Finset I}
    {T Z : Finset (W × V)} {k d K : ℕ} {j : J} {task : J → Task V k}
    {B : A → ↥T → Finset I} {sample : A → Finset ↥T}
    {place : I → (W × V) × Bool} {f z : I → Bool} {s C q t : ℝ}


variable {out : J → Task V k} {a : ℝ} {leaf : Fin k → W × Bool}
    {v : J → W → ℝ} {v' : J → W × Bool → ℝ}

omit [Fintype J] in
lemma Comparison.up (h : Comparison task v' out leaf d a)
    (hu : ∀ j, (task j).Small d → ∀ i, v' j i ≤ v j i.1 + 8 * baseMass d (task j).J)
    (hs : ∀ j, (task j).Small d →
      (∑ i, v' j i) ≤ ∑ i, v j i + 8 * baseMass d (task j).J)
    (hl : ∀ j, ¬ (task j).Small d → (∑ i, v' j i) ≤ ∑ i, v j i +
      24*k * (verts (task j).J).card / (d:ℝ)^3) :
    Comparison task v out (fun c => (leaf c).1) d (a+24) := by
  constructor
  · intro j hj c
    have hh : 1 ≤ baseMass d (task j).J := le_max_left _ _
    linarith only [h.each j hj c,hu j hj (leaf c),hh]
  · intro j hj
    have hh : 1 ≤ baseMass d (task j).J := le_max_left _ _
    linarith only [h.small j hj,hs j hj,hh]
  · intro j hj
    have hb := h.big j hj
    rw [add_mul,add_mul,add_div]
    exact hb.trans (by linarith only [hl j hj])

end LinearArboricity.Terminal.Project
