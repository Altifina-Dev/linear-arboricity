import LinearArboricity.CountCuts

/-! A record of cut and column errors along a branch with the
length as a parameter. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Draw

variable {V A : Type*} [Fintype V] [Fintype A] {W : V → A → ℝ}
    {r t δ : ℝ} {a b c : V → ℝ} {n l : ℕ}

structure Log (W : V → A → ℝ) (r t : ℝ) (n : ℕ) (a b : V → ℝ) (δ : ℝ) (l : ℕ) : Prop where
  steps : ∃ ξ : Fin l → V → ℝ, (∀ i v, |ξ i v| ≤ r) ∧ (∀ i, Tests W r t n (ξ i)) ∧
    (∀ i u, |∑ v, W v u * ξ i v| ≤ 1/r^4) ∧
    ∀ v, |b v - a v - ∑ i, ξ i v| ≤ δ

theorem Log.start (h : ∀ v, |b v - a v| ≤ δ) : Log W r t n a b δ 0 := by
  refine ⟨fun _ _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,?_⟩
  simpa using h

theorem Log.close (h : Log W r t n a b δ l) (hl : (l:ℝ) ≤ r-2) :
    Branch W r t n a b δ := by
  obtain ⟨ξ,hh⟩ := h.steps
  exact ⟨l,ξ,hl,hh⟩

theorem Log.step (h : Log W r t n a b δ l)
    (hu : ∀ v, |c v - b v| ≤ r)
    (ht : Tests W r t n (fun v => c v - b v))
    (hc : ∀ u, |∑ v, W v u * (c v - b v)| ≤ 1/r^4) :
    Log W r t n a c δ (l+1) := by
  obtain ⟨ξ,hh,hξ,he,hv⟩ := h.steps
  refine ⟨Fin.cons (fun v => c v - b v) ξ,?_,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun u => ?_) i
    · simpa only [Fin.cons_zero] using hu
    · simpa only [Fin.cons_succ] using hh u
  · intro i
    refine Fin.cases ?_ (fun u => ?_) i
    · simpa only [Fin.cons_zero] using ht
    · simpa only [Fin.cons_succ] using hξ u
  · intro i
    refine Fin.cases ?_ (fun u => ?_) i
    · simpa only [Fin.cons_zero] using hc
    · simpa only [Fin.cons_succ] using he u
  · intro v
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [show c v - a v - (c v - b v + ∑ i, ξ i v) =
      b v - a v - ∑ i, ξ i v by ring]
    exact hv v

end LinearArboricity.Cut.Draw
