import LinearArboricity.Theorem

open LinearArboricity
open scoped Classical

#print IsLinearForest
#print Partitions
#print HasPartition
#print la
#print RegularEquality
#print LargeMaximumDegree
#print axioms Payment.Prime.splits
#print axioms Channel.RoundBoard.activation
#print axioms Channel.RoundBoard.supply
#print axioms Payment.Endgame.preparations
#print axioms run_stages
#print linear_arboricity
#print axioms linear_arboricity

example : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V), G.IsRegularOfDegree d → la G = d / 2 + 1 :=
  linear_arboricity.1

example : ∃ d₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    d₀ ≤ G.maxDegree → la G ≤ G.maxDegree / 2 + 1 :=
  linear_arboricity.2
