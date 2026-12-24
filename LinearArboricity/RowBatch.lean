import LinearArboricity.CoinRow

/-! A family of concentration tests as one input to the local lemma. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Splitting
open LocalLemma Sampling

universe u

variable {J : Type u} [Fintype J] {I : Type u} [Fintype I]
    {p a t c b v : ℝ} {w : J → ℝ} {S : Finset J}

structure Test (a : ℝ) (S : Finset J) (w : J → ℝ) (v : ℝ) : Prop where
  positive : ∀ j ∈ S, 0 ≤ w j
  rate : ∃ t : ℝ, 0 ≤ t ∧ (∀ j ∈ S, t*w j ≤ 1) ∧
    a + t^2 * (∑ j ∈ S, w j ^ 2) ≤ t * v

def Satisfies (p : ℝ) (R : I → Finset J) (W : I → J → ℝ)
    (u : I → ℝ) (x : J → Bool) : Prop := ∀ i, |centered p (R i) (W i) x| ≤ u i

theorem batch (hp : 0 ≤ p) (hp' : p ≤ 1)
    {R : I → Finset J} {W : I → J → ℝ} {u : I → ℝ}
    (ht : ∀ i, Test a (R i) (W i) (u i))
    (hr : ∀ i, ((R i).card : ℝ) ≤ t)
    (hc : ∀ j, ((univ.filter fun i => j ∈ R i).card : ℝ) ≤ c) :
    Batch (fun _ => coin p) (Satisfies p R W u) (2 * exp (-a)) (c * (2 * exp (-a))) t := by
  let X (i : I) (x : J → Bool) := if ¬ |centered p (R i) (W i) x| ≤ u i then (1:ℝ) else 0
  have he (i) : mean (weight (fun _ => coin p)) (X i) ≤ 2 * exp (-a) := by
    obtain ⟨r,h1,h2,h3⟩ := (ht i).rate
    exact failure hp hp' (ht i).positive h1 h2 h3
  refine ⟨I,I,inferInstance,inferInstance,id,R,X,?_,?_,?_,?_,hr,?_⟩
  · intro i x
    unfold X
    split <;> simp
  · intro i x y h
    simp only [X,reads p (R i) (W i) x y h]
  · intro k
    simpa [sum_filter] using he k
  · intro j
    apply le_trans (sum_le_sum fun i _ => he i)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (by positivity)
  · intro x hall i
    by_contra hn
    have := hall i
    simp [X,hn] at this

end LinearArboricity.Splitting
