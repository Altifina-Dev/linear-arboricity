import LinearArboricity.FullBuildInput
import LinearArboricity.PaymentEndParameters

/-! The split using fixed density and expansion parameters in each batch. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets

open Payment

universe u


def CompleteMain : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] (b : Setup V), Endgame.Parameters b →
    ∀ {σ : Spec V} {u₀ : Dir V} {δ : ℝ} {Y : b.Time → Bag V},
      0 < δ → (∀ i : b.Time, δ * Payment.sep b.w i.val ≤ 1 / 2) →
      (∀ i, Ready σ u₀ b.o δ (b.ks.get i) (b.E i) (Y i)) →
      (∀ i, ∀ e ∈ Y i, e ∉ b.G.edgeSet) → MarkedMain b σ Y

end LinearArboricity.Sockets
