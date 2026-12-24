import LinearArboricity.WaitingProduct
import LinearArboricity.WaitingFamilyTail

/-! Read sets for the pair and family events. A sign matters only if at
least one counted tag uses it. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.TagTest
open Sampling LocalLemma

variable {V J I : Type*} [Fintype V] [Fintype J] [Fintype I]
    {m : V → J → ℕ} {c : V → J → ℝ} {M : I → V → J → ℕ} {C : I → V → J → ℝ}
    {k b r W K : ℝ} {x y : J → Bool}

lemma Data.delta_read (d : Data m c k b) (v : V)
    (h : ∀ j, 0 < m v j → x j = y j) : delta c x v = delta c y v := by
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : 0 < m v j
  · rw [h _ hj]
  · have hh := d.coeff v j
    rw [Nat.eq_zero_of_not_pos hj, Nat.cast_zero, abs_nonpos_iff] at hh
    rw [hh, zero_mul, zero_mul]

noncomputable def pair_inputs (M : I → V → J → ℕ) (u v : V) :=
  univ.filter (fun j => ∃ i, 0 < M i u j ∨ 0 < M i v j)

lemma Level.read (h : Level M C k b K) (u v : V) :
    Reads (pairs C k u v) (pair_inputs M u v) := by
  intro x y he
  refine sum_congr rfl fun i _ => ?_
  have hu := (h.data i).delta_read (x := x) (y := y) u
    (fun j hj => he _ (mem_filter.mpr ⟨mem_univ _,i,.inl hj⟩))
  have hv := (h.data i).delta_read (x := x) (y := y) v
    (fun j hj => he _ (mem_filter.mpr ⟨mem_univ _,i,.inr hj⟩))
  rw [pair, pair, hu, hv]

lemma Level.card (h : Level M C k b K) (u v : V) :
    ((pair_inputs M u v).card : ℝ) ≤ 4*K := by
  have he (j) (hj : j ∈ pair_inputs M u v) : 1 ≤ controls M u v j := by
    obtain ⟨i, hi⟩ := (mem_filter.mp hj).2
    refine le_trans ?_ (single_le_sum (f := fun i => (M i u j : ℝ) + M i v j)
      (fun i _ => by positivity) (mem_univ i))
    change (1 : ℝ) ≤ M i u j + (M i v j : ℝ)
    exact_mod_cast (show 1 ≤ M i u j + M i v j by omega)
  have hh := sum_le_sum he
  rw [sum_const, nsmul_eq_mul, mul_one] at hh
  exact hh.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => controls_nn _ _ _ _)).trans (h.control_sum u v))

lemma Family.read (h : Family m c k b r W) :
    Reads (energy c k) (inputs m univ) := by
  intro x y he
  refine sum_congr rfl fun v _ => ?_
  have hv := h.data.delta_read (x := x) (y := y) v
    (fun j hj => he _ (mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩))
  rw [inc, inc, hv]

lemma Family.card (h : Family m c k b r W) :
    ((inputs m univ).card : ℝ) ≤ 4*k*W := by
  have hv (v) : ((univ.filter fun j => 0 < m v j).card : ℝ) ≤ ∑ j, (m v j : ℝ) := by
    have hh : ∑ _j ∈ univ.filter (fun j => 0 < m v j), (1 : ℝ) ≤ ∑ j, (m v j : ℝ) := by
      refine le_trans (sum_le_sum (g := fun j => (m v j : ℝ)) ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => Nat.cast_nonneg _))
      intro j hj
      change (1 : ℝ) ≤ m v j
      exact_mod_cast (show 1 ≤ m v j from (mem_filter.mp hj).2)
    simpa using hh
  unfold inputs
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum fun v _ => hv v).trans h.size

end LinearArboricity.TagTest
