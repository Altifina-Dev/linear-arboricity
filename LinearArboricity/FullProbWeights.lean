import LinearArboricity.FullProbLocal
import LinearArboricity.WaitingTests

/-! The two weight criteria following Lemma 3.5. They can be used
together in a single family of events. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

variable {I : Type*} {p : ℝ} {β : I → ℝ} {S : Finset I} {j : I}

theorem root_weights (hb : ∀ i, 0 ≤ β i ∧ β i ≤ 1/2)
    (hp : 0 < p) (hj : √p ≤ β j) (hs : ∑ i ∈ S, β i ≤ 1/4 * log (1/p)) :
    p ≤ β j * ∏ i ∈ S, (1-β i) := by
  have hh : √p ≤ exp (-2 * ∑ i ∈ S, β i) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp,exp_le_exp]
    rw [one_div p,log_inv] at hs
    linarith only [hs]
  calc
    _ = √p * √p := (Real.mul_self_sqrt hp.le).symm
    _ ≤ _ := mul_le_mul hj (hh.trans (exponential_complement hb S)) (Real.sqrt_nonneg _) (hb _).1

theorem twice_weights (hb : ∀ i, 0 ≤ β i ∧ β i ≤ 1/2)
    (hj : 2*p ≤ β j) (hs : ∑ i ∈ S, β i ≤ 1/4) :
    p ≤ β j * ∏ i ∈ S, (1-β i) := by
  have hh : 1/2 ≤ exp (-2 * ∑ i ∈ S, β i) :=
    le_trans (by linarith only [hs]) (Real.add_one_le_exp _)
  calc
    _ = 2*p * (1/2) := by ring
    _ ≤ _ := mul_le_mul hj (hh.trans (exponential_complement hb S)) (by norm_num) (hb _).1

variable {Ω J : Type*} [Fintype I] [Fintype J] (P : Inputs Ω J)
  {read : I → Finset J} {bad : I → Ω → Prop} {b : I → ℝ}

/-- Simultaneous avoidance, allowing the two weight rules to be used
on different events. The indicator depends only on the indicated inputs. -/
theorem avoid (hr : ∀ i, P.rv (read i) (fun x => if bad i x then 1 else 0))
    (hm : ∀ i, P.prob (bad i) ≤ b i) (hp : ∀ i, 0 < b i)
    (hb : ∀ i, 0 ≤ β i ∧ β i ≤ 1/2)
    (hc : ∀ i, (2*b i ≤ β i ∧ ∑ j ∈ neighbors id read i, β j ≤ 1/4) ∨
      (√(b i) ≤ β i ∧ ∑ j ∈ neighbors id read i, β j ≤ 1/4 * log (1/b i))) :
    ∃ x, ∀ i, ¬bad i x := by
  let X (i) (x) : ℝ := if bad i x then 1 else 0
  have hu (i) : P.E (X i) ≤ β i * ∏ j ∈ neighbors id read i, (1-β j) := by
    apply (hm i).trans
    rcases hc i with ⟨h,h'⟩|⟨h,h'⟩
    · exact twice_weights hb h h'
    exact root_weights hb (hp i) h h'
  obtain ⟨x,hx⟩ := local_for_sums P id (X := X) (fun i x => by unfold X; split <;> norm_num)
    hr β (fun i => ⟨(hb i).1,(hb i).2.trans_lt (by norm_num)⟩) hu
  refine ⟨x,fun i hi => ?_⟩
  have hh := hx i
  simp [X,hi] at hh

end LinearArboricity.FullProb
