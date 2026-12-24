import LinearArboricity.PaymentEndSupply

/-! Picking the constants for the unprimed stages. Both input
parameters are fixed before the lower bound on ω is chosen, since
the escape estimate depends on the density parameter ρ. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Endgame

open Scale Waiting

universe u

structure Parameters {V : Type u} [Fintype V] (b : Setup V) : Prop where
  positive : 0 < b.θ
  small : b.θ < 1 / 10
  density : 0 < b.ρ
  sparse : b.ρ < 1 / 10
  constant : 100000 ≤ b.C
  walk : Splitting.LargeWalk b.d
  transfer : Transfer.Large power b.d
  escape : 8 * iota b.w ≤ Body.eta b.ρ b.θ

def Preparations : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1/10 → 0 < ρ → ρ < 1/10 →
    ∃ (C W : ℝ), 100000 ≤ C ∧ ∀ w ≥ W, ∃ d₀ : ℕ,
    ∀ {V : Type u} [Fintype V] [Nonempty V] (b : Setup V),
      b.θ = θ → b.ρ = ρ → b.C = C → b.w = w → d₀ ≤ b.d → Parameters b → Prepared b

theorem Parameters.one {V : Type u} [Fintype V] {b : Setup V} (h : Parameters b) : b.θ ≤ 1 :=
  h.small.le.trans (by norm_num)

end LinearArboricity.Payment.Endgame
