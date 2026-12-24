import LinearArboricity.SamplingScale

/-!
# Approximating a convex combination by a short sequence of columns

A deterministic choice at each step suffices. Against a given vector,
some column has scalar product no greater than the scalar product with the
average. Applying this to the residual gives the same squared error as
independent sampling with replacement in §3.6.
-/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

variable {U V : Type*} [Fintype U] [Fintype V]

private theorem column_le (X : V → U → ℝ) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hs : ∑ v, p v = 1) (b : U → ℝ) :
    ∃ v, ∑ u, b u * X v u ≤ ∑ u, b u * (∑ w, p w * X w u) := by
  have he : ∑ u, b u * (∑ w, p w * X w u) =
      ∑ w, p w * (∑ u, b u * X w u) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [he]
  have hn : (univ : Finset V).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hs
    norm_num at hs
  obtain ⟨v, _, hmin⟩ := exists_min_image univ (fun w ↦ ∑ u, b u * X w u) hn
  refine ⟨v, ?_⟩
  have h := sum_le_sum (s := univ) (fun w hw ↦ mul_le_mul_of_nonneg_left (hmin w hw) (hp w))
  rw [← sum_mul, hs, one_mul] at h
  exact h

theorem finite_approx (X : V → U → ℝ) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hs : ∑ v, p v = 1) (c : ℝ) (hb : ∀ v, ∑ u, (X v u)^2 ≤ c) (k : ℕ) :
    ∃ f : Fin k → V, ∑ u, ((∑ i, X (f i) u) - k * ∑ v, p v * X v u)^2 ≤ k * c := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih
    let a (u) := ∑ v, p v * X v u
    let y (u) := (∑ i, X (f i) u) - k * a u
    obtain ⟨v, hv⟩ := column_le X p hp hs (fun u ↦ y u - a u)
    change ∑ u, (y u - a u) * X v u ≤ ∑ u, (y u - a u) * a u at hv
    have he (u) : ((∑ i, X (Fin.cons (α := fun _ ↦ V) v f i) u) - ((k + 1 : ℕ) : ℝ) * a u)^2 =
        (y u)^2 + (X v u)^2 + 2 * ((y u - a u) * X v u) -
          2 * ((y u - a u) * a u) - (a u)^2 := by
      rw [Fin.sum_univ_succ, Nat.cast_add, Nat.cast_one]
      simp only [Fin.cons_zero, Fin.cons_succ, y]
      ring
    refine ⟨Fin.cons (α := fun _ ↦ V) v f, ?_⟩
    change ∑ u, ((∑ i, X (Fin.cons (α := fun _ ↦ V) v f i) u) - ((k + 1 : ℕ) : ℝ) * a u)^2 ≤ _
    simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [Nat.cast_add, Nat.cast_one]
    change ∑ u, (y u)^2 ≤ k * c at hf
    have ha : 0 ≤ ∑ u, (a u)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith only [hf, hv, hb v, ha]

end LinearArboricity.Cut
