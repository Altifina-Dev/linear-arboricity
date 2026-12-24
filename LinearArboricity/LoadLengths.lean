import LinearArboricity.Finalize

/-! From the pool and window estimates to the clean edge counts in §12. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

open Kind

universe u

variable {V : Type u} [Fintype V] {n d : ℕ} {Z : Finset V}
    {L : Fin n → SimpleGraph V} {k : Fin n → Kind} {θ τ Λ d' : ℝ}

structure Lengths (L : Fin n → SimpleGraph V) (k : Fin n → Kind) (Z : Finset V)
    (d : ℕ) (θ τ Λ d' : ℝ) : Prop where
  pool : ∀ i ∈ family k large, (1 - θ / 50) * τ * (1 + θ / 2) * d ≤
    ((L i).edgeFinset.card : ℝ)
  windows : ∀ i ∈ family k small, τ ^ 2 * d * Λ ^ 260 ≤ ((L i).edgeFinset.card : ℝ)
  cycle : ∀ i ∈ family k stage, d * log d ^ 10 ≤ ((L i).edgeFinset.card : ℝ)
  remainder : ∀ i ∈ family k rest, d' * log d' ^ 10 ≤ ((L i).edgeFinset.card : ℝ)
  ports : ∀ i ∈ family k large, (1 - θ / 50) * (L i).edgeFinset.card ≤
    ((clean L Z i).edgeFinset.card : ℝ)
  saved : ∀ i, k i ≠ large → ((L i).edgeFinset.card : ℝ) / 100 ≤
    ((clean L Z i).edgeFinset.card : ℝ)

theorem Lengths.first (h : Lengths L k Z d θ τ Λ d') (hθ : 0 < θ)
    (hθ' : θ < 1 / 10) (ht : 0 < τ) (i : Fin n) (hi : i ∈ family k large) :
    (1 + 0.4 * θ) * τ * d ≤ ((clean L Z i).edgeFinset.card : ℝ) := by
  have hs : 1 + 0.4 * θ ≤ (1 - θ / 50) * (1 - θ / 50) * (1 + θ / 2) := by
    nlinarith only [hθ, mul_lt_mul_of_pos_left hθ' hθ, pow_pos hθ 3]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h.pool i hi)
    (show 0 ≤ 1 - θ / 50 by linarith)).trans (h.ports i hi))
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ τ * d by positivity)]

theorem Lengths.other (h : Lengths L k Z d θ τ Λ d')
    {a : Kind} (ha : a ≠ large) {b : ℝ} (hb : ∀ i ∈ family k a,
      b ≤ ((L i).edgeFinset.card : ℝ)) (i : Fin n) (hi : i ∈ family k a) :
    b / 100 ≤ ((clean L Z i).edgeFinset.card : ℝ) :=
  (div_le_div_of_nonneg_right (hb i hi) (by norm_num)).trans
    (h.saved i (fun e => ha ((mem_filter.mp hi).2.symm.trans e)))

end LinearArboricity.Cycles
