import LinearArboricity.WaitingTransfer

/-! Lower bound on the expected test gain and concentration after deletion
of close pairs. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Transfer

open LocalLemma Sampling

variable {E : Type*} [Fintype E] {N : E → Finset E} {ψ : E → ℝ} {D p : ℝ}

lemma isolation_mean (N : E → Finset E) (i : E) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p - (N i).card * p ^ 2 ≤ mean (weight (fun _ : E => coin p))
      (fun x => if isolated N x i then 1 else 0) := by
  let w := weight (fun _ : E => coin p)
  let A (x : E → Bool) : ℝ := if x i then 1 else 0
  let B (j : E) (x : E → Bool) : ℝ := if x i = true ∧ x j = true then 1 else 0
  have ha : mean w A = p := mean_bit (q := fun _ => p) i
  have hb (j) (hj : j ∈ (N i).erase i) : mean w (B j) = p ^ 2 := by
    have hh := Cycles.Ranks.mean_pair (p := fun _ : E => coin p) (fun _ => coin_sum _)
      (mem_erase.mp hj).1.symm (fun a b => if a = true ∧ b = true then 1 else 0)
    refine hh.trans ?_
    simp [mean, coin, sq]
  have hs : mean w (fun x => ∑ j ∈ (N i).erase i, B j x) ≤ (N i).card * p ^ 2 := by
    have he : mean w (fun x => ∑ j ∈ (N i).erase i, B j x) =
        ∑ j ∈ (N i).erase i, mean w (B j) := by
      unfold mean
      simp only [mul_sum]
      rw [sum_comm]
    rw [he, sum_congr rfl hb, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le) (sq_nonneg _)
  have he : mean w A - mean w (fun x => ∑ j ∈ (N i).erase i, B j x) ≤
      mean w (fun x => if isolated N x i then 1 else 0) := by
    rw [← mean_sub]
    refine mean_le (fun _ => prod_nonneg fun _ _ => coin_pos hp hp' _) ?_
    intro x
    have hn (j) : 0 ≤ B j x := by unfold B; split <;> norm_num
    have hh : 0 ≤ ∑ j ∈ (N i).erase i, B j x := sum_nonneg fun _ _ => hn _
    by_cases h : isolated N x i
    · simp [A, h, h.1, hh]
    by_cases hc : x i = true
    · have h' : ¬ ∀ j ∈ N i, j ≠ i → x j ≠ true := fun hu => h ⟨hc, hu⟩
      push_neg at h'
      obtain ⟨j, hj, hj', hx⟩ := h'
      have hl := single_le_sum (f := fun j => B j x) (fun _ _ => hn _)
        (mem_erase.mpr ⟨hj', hj⟩)
      change B j x ≤ _ at hl
      rw [show B j x = 1 by simp [B, hc, hx]] at hl
      simp [A, h, hc, hl]
    · simp [A, h, hc, hh]
  rw [ha] at he
  exact le_trans (sub_le_sub_left hs p) he

lemma Neighbors.expectation (h : Neighbors N D) (a : Test ψ D) :
    1 / (20 * D ^ 2) ≤ mean (weight (fun _ : E => coin (1 / D ^ 2))) (gain N ψ) := by
  let p := 1 / D ^ 2
  have hd : 1 ≤ D := by linarith only [h.size]
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := by
    unfold p
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ hd
  let w := weight (fun _ : E => coin p)
  let B (i : E) (x : E → Bool) : ℝ := if isolated N x i then 1 else 0
  have he : mean w (gain N ψ) = ∑ i, ψ i * mean w (B i) := by
    simp_rw [← mul_mean, mean, gain, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    by_cases hx : isolated N x i <;> simp [B, hx]
  refine le_trans ?_ he.ge
  refine le_trans (b := ∑ i, ψ i * (p / 2)) ?_ (sum_le_sum ?_)
  · rw [← sum_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right a.lo (half_pos (by unfold p; positivity)).le)
    unfold p
    exact le_of_eq (by ring)
  · intro i _
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (isolation_mean N i hp hp')) (a.nonneg i)
    have hh := mul_le_mul_of_nonneg_right (h.card i) (sq_nonneg p)
    have he' : D ^ 2 / 2 * p ^ 2 = p / 2 := by
      unfold p
      field_simp
    linarith only [hh, he']

end LinearArboricity.Transfer
