import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Linear forests and edge partitions in the notation of §1 of v44. -/

open scoped Classical

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {q : ℕ}

/-- A forest of maximum degree at most two. Isolated vertices are allowed. -/
def IsLinearForest (G : SimpleGraph V) : Prop :=
  G.IsAcyclic ∧ ∀ v, G.degree v ≤ 2

/-- All color classes are spanning. There are no extra edges, and each
edge of G belongs to exactly one color class. Empty classes are allowed. -/
def Partitions (G : SimpleGraph V) (F : Fin q → SimpleGraph V) : Prop :=
  (∀ i, IsLinearForest (F i)) ∧ (∀ i, F i ≤ G) ∧
  ∀ x y, G.Adj x y ↔ ∃! i, (F i).Adj x y

def HasPartition (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ F : Fin q → SimpleGraph V, Partitions G F

end LinearArboricity
