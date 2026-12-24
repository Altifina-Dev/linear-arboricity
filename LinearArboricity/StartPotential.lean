import LinearArboricity.GirthRadius
import LinearArboricity.Pool

/-! Initializing the potential on the sparse part of the actual
decomposition obtained from §8.2. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x : V} {D : ℝ} {w : V → V → ℝ} {m s k g : ℕ}

open Real Scale

variable {d : ℕ}

theorem scale (h : Growth 300 d) :
    4 * ((excess d : ℝ) + 1)^3 * exp 3 ≤ exp (2 / 3 * log (L2 d)) := by
  have hh := h.log_log
  norm_num at hh
  have hl := lt_trans zero_lt_one h.log_degree
  have he : (excess d : ℝ) + 1 ≤ exp (2 + 75 * base d) := by
    rw [exp_add, show (75 : ℝ) = ((75 : ℕ) : ℝ) by norm_num,exp_nat_mul,base,exp_log hl]
    have hc := Nat.ceil_lt_add_one (pow_nonneg hl.le 75)
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 2) (pow_nonneg hl.le 75)
    unfold excess
    linarith only [hc,ht,one_le_pow₀ h.log_degree.le (n := 75)]
  apply le_trans (b := exp 3 * exp (2 + 75 * base d)^3 * exp 3)
  · have hb : (4 : ℝ) ≤ exp 3 := by linarith only [add_one_le_exp 3]
    gcongr
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp,L2,E,log_exp,Nat.cast_ofNat]
  nlinarith only [hh]

theorem excess_pos (h : Growth 33 d) : 1 ≤ excess d :=
  Nat.ceil_pos.mpr (pow_pos (lt_trans zero_lt_one h.log_degree) _)

def Start (H : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ x : V, ∀ E : Finset (Sym2 V), ∀ σ : ℝ, 0 ≤ σ → σ ≤ 2 * L2 d ^ 3 / d →
    phi H x (excess d) (girth d) E σ ≤ initialBound (excess d) (L2 d)

theorem start {B N H : SimpleGraph V} {P : Finset (SimpleGraph V)} {ρ θ : ℝ}
    (h : Pool.Large d) (hg : G.IsRegularOfDegree d)
    (b : Body.Prepared G B N H P d ρ θ) : Start H d := by
  have hh : H ≤ G := by
    have hu : H ≤ G \ (B ⊔ N) := by rw [b.bundle.cover]; exact le_sup_left
    exact fun _ _ he => (hu he).1
  have hd (y : V) : H.degree y ≤ d := (degree_le_of_le hh).trans (hg y).le
  intro x E σ hσ hl
  exact initial h.regular.dpos (by linarith only [h.regular.scale] : 4 ≤ L2 d)
    (fun y => Nat.cast_le.mpr (hd y))
    (thin_of_sparse h.growth h.regular b.bundle.sparse hd x) (excess_pos h.growth)
    (scale h.costs) hσ hl E

end LinearArboricity.Potential
