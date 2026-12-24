import LinearArboricity.Balance
import Mathlib.Data.Real.Archimedean

/-! The two forms of balanced choice used in §3. Choices have positive
weight. A column with integral prescribed weight is filled exactly when
all prescribed column weights are integers. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w

variable {I : Type u} {J : Type v} {E : Type w} [Fintype I] [Fintype J] [Fintype E]

theorem exact_assignment {w : I → J → ℝ} {b : J → ℕ}
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = 1)
    (hc : ∀ j, ∑ i, w i j = b j) :
    ∃ f : I → J, (∀ i, 0 < w i (f i)) ∧ ∀ j, (univ.filter fun i => f i = j).card = b j := by
  obtain ⟨f, hf, hb⟩ := assign hw hr (fun j => (hc j).le)
  have he : ∑ j, (univ.filter fun i => f i = j).card = ∑ j, b j := by
    have h1 : (∑ j, (b j : ℝ)) = Fintype.card I := by
      simp_rw [← hc]
      rw [sum_comm]
      simp [hr]
    have h2 : (∑ j, (univ.filter fun i => f i = j).card) = Fintype.card I := by
      have eq (j : J) : (univ.filter fun i => f i = j).card =
          ∑ i, if f i = j then 1 else 0 := by simp
      simp_rw [eq]
      rw [sum_comm]
      simp
    rw [h2]
    exact_mod_cast h1.symm
  exact ⟨f, hf, fun j => (sum_eq_sum_iff_of_le fun k _ => hb k).mp he j (mem_univ _)⟩

/-- Each row may have its own set of available elements, represented by
the positive entries of that row. -/
theorem balanced_choice (p : I → E → ℝ) (c : I → E → J)
    (hp : ∀ i e, 0 ≤ p i e) (hr : ∀ i, ∑ e, p i e = 1) :
    ∃ a : I → E, (∀ i, 0 < p i (a i)) ∧ ∀ j,
      (univ.filter fun i => c i (a i) = j).card ≤
        ⌈∑ i, ∑ e ∈ univ.filter (fun e => c i e = j), p i e⌉₊ := by
  let w i j := ∑ e ∈ univ.filter (fun e => c i e = j), p i e
  have hw (i j) : 0 ≤ w i j := sum_nonneg fun e _ => hp i e
  have hs (i) : ∑ j, w i j = 1 := by
    simp only [w, sum_filter]
    rw [sum_comm]
    simp [hr]
  obtain ⟨f, hf, hb⟩ := assign hw hs (fun j => Nat.le_ceil _)
  have he (i) : ∃ e, 0 < p i e ∧ c i e = f i := by
    by_contra! h
    refine (hf i).not_ge (sum_nonpos fun e he => le_of_not_gt fun h' => ?_)
    exact h e h' (mem_filter.mp he).2
  choose a ha heq using he
  refine ⟨a, ha, fun j => ?_⟩
  simp_rw [heq]
  exact hb j

end LinearArboricity.Balance
