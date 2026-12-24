import LinearArboricity.FullMarkedMain

/-! The additional hypotheses available to the split of a marked batch.
The parameters C and w are fixed before the large-degree threshold. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets

open Payment

universe u

def Main : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 / 10 →
    ∃ (C W : ℝ), 1 ≤ C ∧ ∀ w ≥ W, ∃ d₀ : ℕ,
    ∀ {V : Type u} [Fintype V] [Nonempty V] (b : Setup V),
      b.θ = θ → b.C = C → b.w = w → d₀ ≤ b.d → Splitting.LargeWalk b.d →
      ∀ {σ : Spec V} {u₀ : Dir V} {δ : ℝ} {Y : b.Time → Bag V},
      0 < δ → (∀ i : b.Time, δ * Payment.sep b.w i.val ≤ 1 / 2) →
      (∀ i, Ready σ u₀ b.o δ (b.ks.get i) (b.E i) (Y i)) →
      (∀ i, ∀ e ∈ Y i, e ∉ b.G.edgeSet) → MarkedMain b σ Y

end LinearArboricity.Sockets
