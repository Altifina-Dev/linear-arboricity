import LinearArboricity.CostSplit
import LinearArboricity.RowBatch

/-! Combine both witness constraints and the degree and walk tests. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open LocalLemma Sampling Potential

universe u

variable {J V I : Type u} [Fintype J] [Fintype V] [Fintype I] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} {x p α σ b : ℝ} {τ : Bool → ℝ} {s g : ℕ}

structure Rows (x : ℝ) (R : I → Finset J) (W : I → J → ℝ) (v : I → ℝ) : Prop where
  test : ∀ i, Test (x^60) (R i) (W i) (v i)
  size : ∀ i, ((R i).card : ℝ) ≤ rowLimit x
  overlap : ∀ j, ((univ.filter fun i => j ∈ R i).card : ℝ) ≤ colLimit x

theorem choose (hx : 16 ≤ x) (hn : ((s*g+1 : ℕ) : ℝ) ≤ exp (x^2))
    (hp : 0 ≤ p) (hp' : p ≤ 1) {R : I → Finset J} {W : I → J → ℝ} {v : I → ℝ}
    (hr : Rows x R W v) (P : Bool → (J → Bool) → Prop)
    (ht : ∀ i, Batch (fun _ => coin p) (P i) (termCost x)
      (((s*g+1 : ℕ) : ℝ)*termCost x) (rowLimit x)) :
    ∃ z, (∀ i, P i z) ∧ Satisfies p R W v z := by
  have h := ((ht true).and (ht false)).and (batch hp hp' hr.test hr.size hr.overlap)
  have he : 0 ≤ both s g x + colLimit x * bitCost x := by
    unfold both termCost colLimit bitCost
    positivity
  obtain ⟨z,_,⟨h₁,h₂⟩,h₃⟩ := h.choose (fun _ => coin_pos hp hp') (fun _ => coin_sum p)
    he (cost hx hn)
  exact ⟨z,by rintro (_|_) <;> assumption,h₃⟩

theorem row_size (hn : ((s*g+1 : ℕ) : ℝ) ≤ exp (x^2)) :
    ((s*g : ℕ) : ℝ) ≤ rowLimit x := by
  exact (Nat.cast_le.mpr (Nat.le_succ _)).trans (hn.trans (Real.exp_le_exp.mpr
    (by linarith only [sq_nonneg x] : x^2 ≤ 4*x^2)))

end LinearArboricity.Splitting
