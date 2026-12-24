import LinearArboricity.ClusterCore
import LinearArboricity.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Theorem 2.1 of v44 in the case without detachable edges. These definitions
state the required result. Applications take it as a hypothesis. -/

open scoped Classical
open Finset

namespace LinearArboricity
universe u

variable {V : Type u} [Fintype V]

def Receiver (F : SimpleGraph V) (A : Finset (Finset V)) (θ : ℝ) : Prop :=
  ∀ U ∈ A, θ / 200 * U.card ≤ ((U.filter fun x => F.degree x ≤ 1).card : ℝ)

structure ExteriorFamily (A : Finset (Finset V)) (d : ℕ) : Prop where
  size : ∀ U ∈ A, (d : ℝ) ^ (0.04 : ℝ) ≤ (U.card : ℝ) ∧ U.card ≤ d ^ 3
  overlap : ∀ v, (A.filter fun U => v ∈ U).card ≤ d ^ 3

/-- The receiver index r can be called color 0 by permuting the colors. -/
def ExteriorColoring (V : Type u) [Fintype V] (d q : ℕ) (θ ρ : ℝ) : Prop :=
  ∀ (G : SimpleGraph V) (A : Finset (Finset V)), (∀ v, G.degree v ≤ d) →
    (∀ Y : Finset V, (Y.card : ℝ) ≤ (1 + θ) * d → Cluster.Sparse G d ρ Y) →
    ExteriorFamily A d →
    ∃ (F : Fin q → SimpleGraph V) (r : Fin q), Partitions G F ∧ Receiver (F r) A θ

def ExteriorColoringTheorem : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1 / 10 → 0 < ρ → ρ < 1 / 10 →
    ∃ D : ℕ, ∀ k : ℕ, D ≤ 2 * k + 1 → ∀ (V : Type u) [Fintype V] [Nonempty V],
      ExteriorColoring V (2 * k + 1) (k + 1) θ ρ

end LinearArboricity
