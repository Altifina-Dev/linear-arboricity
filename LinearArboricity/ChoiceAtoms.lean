import LinearArboricity.ChoiceTests

/-! Exact probabilities for survival and isolation in a matching round. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cycles.Nibble

open Sampling LocalLemma

variable {Z : Type*} [Fintype Z]

noncomputable def prob (p : ℝ) (P : (Z → Bool) → Prop) : ℝ :=
  mean (weight (fun _ : Z ↦ coin p)) (fun z ↦ if P z then 1 else 0)

theorem prescribed (p : ℝ) (S : Finset Z) (v : Z → Bool) :
    prob p (fun z ↦ ∀ i ∈ S, z i = v i) = ∏ i ∈ S, coin p (v i) := by
  let g (i : Z) (a : Bool) := if i ∈ S then (if a = v i then coin p a else 0) else coin p a
  have he (z : Z → Bool) : weight (fun _ : Z ↦ coin p) z *
      (if ∀ i ∈ S, z i = v i then 1 else 0) = ∏ i, g i (z i) := by
    by_cases h : ∀ i ∈ S, z i = v i
    · rw [if_pos h, mul_one]
      refine prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · simp [g, hi, h i hi]
      · simp [g, hi]
    · rw [if_neg h, mul_zero]
      push_neg at h
      obtain ⟨i, hi, hn⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [g, hi, hn])).symm
  have hg (i) : ∑ a, g i a = if i ∈ S then coin p (v i) else 1 := by
    by_cases h : i ∈ S
    · simp [g, h]
    · simp [g, h, coin]
  unfold prob mean
  have hh (z : Z → Bool) :
      (@ite ℝ (∀ i ∈ S, z i = v i) (Classical.propDecidable _) 1 0) =
      (if ∀ i ∈ S, z i = v i then 1 else 0) := by
    by_cases h : ∀ i ∈ S, z i = v i <;> simp [h]
  simp only [hh, he]
  rw [← Fintype.prod_sum g]
  simp_rw [hg]
  rw [← prod_filter, filter_mem_eq_inter, univ_inter]

theorem none_marked (p : ℝ) (S : Finset Z) :
    prob p (fun z ↦ ∀ i ∈ S, z i = false) = (1-p)^S.card := by
  rw [prescribed p S (fun _ ↦ false)]
  simp [coin]

theorem only_marked (p : ℝ) (S : Finset Z) (j : Z) (hj : j ∈ S) :
    prob p (fun z ↦ z j = true ∧ ∀ i ∈ S, i ≠ j → z i = false) =
      p * (1-p)^(S.card - 1) := by
  let v (i : Z) := decide (i = j)
  have he : (fun z : Z → Bool ↦ z j = true ∧ ∀ i ∈ S, i ≠ j → z i = false) =
      (fun z ↦ ∀ i ∈ S, z i = v i) := by
    funext z
    apply propext
    constructor
    · intro h i hi
      by_cases h' : i = j
      · simp [h', h.1, v]
      · simp [h.2 i hi h', v, h']
    · intro h
      refine ⟨by simpa [v] using h j hj, fun i hi hn ↦ ?_⟩
      simpa [v, hn] using h i hi
  rw [he, prescribed, ← mul_prod_erase _ _ hj, ← card_erase_of_mem hj, ← prod_const]
  refine congrArg₂ (· * ·) (by simp [v, coin]) (prod_congr rfl fun i hi ↦ ?_)
  simp [v, (mem_erase.mp hi).1, coin]

theorem prob_tests (p : ℝ) {K : Type*} (B : Finset K) (P : (Z → Bool) → K → Prop) :
    mean (weight (fun _ : Z ↦ coin p)) (tests B P) =
      ∑ e ∈ B, prob p (fun z ↦ P z e) := by
  have he (z) : tests B P z = ∑ e ∈ B, if P z e then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp only [he, mean, mul_sum, prob]
  exact sum_comm

end LinearArboricity.Cycles.Nibble
