import LinearArboricity.CutTransferCollision
import LinearArboricity.CutTransferIncident

/-! Independent random sets of small total occupancy admit a disjoint choice. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Collision

open LocalLemma

variable {U I : Type*} [Fintype U] [Fintype I] {A : I → Type*} [∀ i, Fintype (A i)]
    {p : ∀ i, A i → ℝ} {S : ∀ i, A i → Finset U}

omit [Fintype U] [Fintype I] [∀ i, Fintype (A i)] in
theorem hit_nonneg (S : ∀ i, A i → Finset U) (v : U) (i : I) (a : A i) :
    0 ≤ hit S v i a := by unfold hit; split <;> norm_num

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem conflict_nonneg (S : ∀ i, A i → Finset U) (a : I × I) (x : ∀ j, A j) :
    0 ≤ conflict S a x := by
  unfold conflict
  split
  · exact le_rfl
  · exact sum_nonneg fun _ _ ↦ mul_nonneg (hit_nonneg _ _ _ _) (hit_nonneg _ _ _ _)

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem no_conflict {i j : I} (h : i ≠ j) {x : ∀ j, A j} (hs : conflict S (i,j) x < 1) :
    Disjoint (S i (x i)) (S j (x j)) := by
  refine disjoint_left.mpr fun v hi hj ↦ ?_
  have hh := single_le_sum (f := fun u ↦ hit S u i (x i) * hit S u j (x j))
    (fun _ _ ↦ mul_nonneg (hit_nonneg _ _ _ _) (hit_nonneg _ _ _ _)) (mem_univ v)
  simp only [conflict, if_neg h] at hs
  have he := hh.trans_lt hs
  simp [hit, hi, hj] at he

theorem choose_disjoint (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    {k b : ℝ} (hb : 0 ≤ b) (hk : ∀ i a, ((S i a).card : ℝ) ≤ k)
    (hl : ∀ v, ∑ j, load p S j v ≤ b) (hsmall : k*b ≤ 1/16) :
    ∃ x : ∀ i, A i, (∀ i, 0 < p i (x i)) ∧ ∀ i j, i ≠ j → Disjoint (S i (x i)) (S j (x j)) := by
  let F (a : I × I) := 2 * charge p S a.1 a.2
  have hf (a) : 0 ≤ F a := mul_nonneg (by norm_num) (charge_nonneg hp _ _ _)
  have he (i j) : F (i,j) = F (j,i) := congrArg (2 * ·) (charge_swap p S i j)
  have hr (i : I) : ∑ j, F (i,j) ≤ 1/8 := by
    change ∑ j, 2 * charge p S i j ≤ 1/8
    rw [← mul_sum]
    linarith only [charge_sum hp hs hb hk hl i, hsmall]
  have hh (a : I × I) : F a < 1 := by
    have hu := single_le_sum (f := fun j ↦ F (a.1,j)) (fun j _ ↦ hf (a.1,j)) (mem_univ a.2)
    exact (hu.trans (hr _)).trans_lt (by norm_num)
  have hread (a : I × I) (x y : ∀ i, A i) (h : ∀ i ∈ reads a, x i = y i) :
      conflict S a x = conflict S a y := by
    have hu := h a.1 (by simp [reads])
    have hv := h a.2 (by simp [reads])
    simp only [conflict, hu, hv]
  have hmean (a : I × I) : mean (weight p) (conflict S a) ≤
      F a * ∏ j ∈ near a, (1 - F j) := by
    have hq : (1:ℝ)/2 ≤ ∏ j ∈ near a, (1 - F j) :=
      le_trans (by linarith only [near_bound hf he hr a]) (product_bound hf hh _)
    refine le_trans (conflict_mean hp hs S a) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (hf a))
    unfold F
    exact le_of_eq (by ring)
  obtain ⟨x, hx, hc⟩ := independent_inputs id p hp hs (conflict S) (conflict_nonneg S)
    reads hread near (fun _ _ h e ↦ (h e).elim) (fun a b _ h ↦ far a b h)
    F (fun a ↦ ⟨hf a, hh a⟩) hmean
  refine ⟨x, fun i ↦ ?_, fun i j h ↦ no_conflict h ?_⟩
  · have hn : p i (x i) ≠ 0 := fun h ↦ hx.ne' (prod_eq_zero (mem_univ i) h)
    exact lt_of_le_of_ne (hp i _) hn.symm
  · have hh' := hc (i,j)
    rw [sum_filter, sum_eq_single (i,j)] at hh'
    · simpa using hh'
    · intro a _ ha
      simp [ha]
    · simp

end LinearArboricity.Cut.Collision
