import LinearArboricity.Reduction
import LinearArboricity.CycleIndex

/-! Regular host for v44 Theorem 4.2, with a paint assignment for edges
that will become pendant. The old-vertex degree estimate counts each of
these edges only at its designated end. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.Detach

universe u

variable {V : Type u} [Fintype V] {n q : ℕ}

/-- The class code cl may be any choice of one identifier per class. -/
structure Marked (G E : SimpleGraph V) (x : Sym2 V → V) (cl : Sym2 V → Sym2 V)
    (d : ℕ) (ε : ℝ) : Prop where
  subset : E ≤ G
  designated : ∀ e ∈ E.edgeFinset, x e ∈ e
  local_bound : ∀ v, ((E.edgeFinset.filter fun e ↦ x e = v).card : ℝ) ≤ ε * d
  class_bound : ∀ c, ((E.edgeFinset.filter fun e ↦ cl e = c).card : ℝ) ≤ ε * d

structure Built (G E : SimpleGraph V) (x : Sym2 V → V) (cl : Sym2 V → Sym2 V)
    (A : Finset (Finset V)) (d : ℕ) (θ : ℝ)
    (R : SimpleGraph V) (F : Fin q → SimpleGraph V) (r : Fin q)
    (B M : SimpleGraph V) (T : Fin n → SimpleGraph V) (paint : Sym2 V → Fin q) : Prop where
  subset : R ≤ E
  host : Host (G \ R) A d θ (Function.Embedding.refl V) (G \ R) F r B M T
  index : ∃ C, Index F r C ∧ ∀ i, T i ≤ C i
  kept : E \ R ≤ F r
  avoid : ∀ e ∈ R.edgeFinset, paint e ≠ r
  distinct : ∀ e ∈ R.edgeFinset, ∀ e' ∈ R.edgeFinset, cl e = cl e' → paint e = paint e' → e = e'
  room : ∀ i v, (F i).degree v + (R.edgeFinset.filter fun e ↦ x e = v ∧ paint e = i).card ≤ 2

def RegularConstruction : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1 / 10 → 0 < ρ → ρ < 1 / 10 →
    ∃ ε : ℝ, 0 < ε ∧ ∃ D : ℕ, ∀ k : ℕ, D ≤ 2 * k + 1 →
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) (A : Finset (Finset V)),
      G.IsRegularOfDegree (2 * k + 1) →
      (∀ Y : Finset V, (Y.card : ℝ) ≤ (1 + θ) * ((2 * k + 1 : ℕ) : ℝ) →
        Cluster.Sparse G (2 * k + 1) (ρ / 2) Y) →
      ExteriorFamily A (2 * k + 1) →
      ∀ (E : SimpleGraph V) (x : Sym2 V → V) (cl : Sym2 V → Sym2 V),
      Marked G E x cl (2 * k + 1) ε →
      ∃ (R : SimpleGraph V) (F : Fin (k + 1) → SimpleGraph V) (r : Fin (k + 1))
        (B M : SimpleGraph V) (n : ℕ) (T : Fin n → SimpleGraph V) (paint : Sym2 V → Fin (k + 1)),
        Built G E x cl A (2 * k + 1) θ R F r B M T paint

end LinearArboricity.Cycles.Detach
