import LinearArboricity.PaymentRun
import LinearArboricity.Ranks

/-! The primed splitting input is a single group of power-of-two
cost. Its ambient graph already contains the current receiver. Old
sets and newly specified measures have separate overlap scales. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}

structure Input (G H L M : SimpleGraph V) (X : Finset V) (A : Finset (Finset V))
    (μ : I → V → ℝ) (N : I → ℝ) (d p k : ℕ) (η : ℝ) (a : V → V → ℕ) : Prop where
  scale : p ≤ d
  power : ∃ n : ℕ, k = 2^n
  low : p ≤ 8*k
  high : k ≤ p
  lower : 1 / (log p)^((1:ℝ)/16) ≤ η
  receiver : Transfer.Receiver G L M X
  ranks : Ranks G H p a
  unused : ∀ u v, H.Adj u v → ¬(L ⊔ M).Adj u v
  degree : ∀ v, H.degree v ≤ 2*k
  blocked : ∀ v, (degIn H X v:ℝ) ≤ η*p
  previous : Watch d 6 A
  measures : Protect.Measures μ N 6 p

structure Output (G H L M : SimpleGraph V) (X : Finset V) (A : Finset (Finset V))
    (μ : I → V → ℝ) (N : I → ℝ) (p k : ℕ) (K : ℝ) where
  F : Fin k → SimpleGraph V
  B : SimpleGraph V
  U : SimpleGraph V
  Z : Finset V
  receiver : Transfer.Receiver G B U Z
  extends_receiver : L ⊔ M ≤ B ⊔ U
  grows : X ⊆ Z
  account : ∀ e : Sym2 V, count (L ⊔ M) e + count H e =
    count (B ⊔ U) e + ∑ j, count (F j) e
  degree : ∀ j v, (F j).degree v ≤ 2
  girth : ∀ j, Directions.Girth (F j) (Free.target p)
  windows : ∀ j, Sequence.Windows (F j)
    (Sequence.survives G.edgeFinset Z) (Free.window p) 10
  previous : Loss X Z A (K / log p)
  measures : ∀ i, ∑ v ∈ Z \ X, μ i v ≤ K / log p * N i

def Procedure (D : ℕ) (ε K : ℝ) :=
  ∀ {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {η : ℝ},
    D ≤ p → η ≤ ε → Input G H L M X A μ N d p k η a →
    Nonempty (Output G H L M X A μ N p k K)

def Splits := ∃ (D : ℕ) (ε K : ℝ), 0 < ε ∧ 1 ≤ K ∧ Procedure.{u} D ε K

end LinearArboricity.Payment.Prime
