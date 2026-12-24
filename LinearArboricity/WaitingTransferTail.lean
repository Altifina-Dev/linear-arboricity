import LinearArboricity.WaitingTransferMean

/-! A deviation estimate for separation, with the influence sum
independent of the size of the support of a weight function. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Transfer
open LocalLemma Sampling

variable {E : Type*} [Fintype E] {N : E → Finset E} {ψ : E → ℝ} {D H : ℝ}

lemma Neighbors.squares (h : Neighbors N D) (a : Test ψ D) :
    (D ^ 3) ^ 2 * ∑ e ∈ trials N ψ, 1 * influence N ψ e ^ 2 ≤ 1 := by
  have hp : 0 < D := by linarith only [h.size]
  have hh (e) : 1 * influence N ψ e ^ 2 ≤ influence N ψ e * (1 / D ^ 8) := by
    rw [one_mul, sq]
    exact mul_le_mul_of_nonneg_left (h.influence_le a e).2 (h.influence_le a e).1
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := trials N ψ) fun e _ => hh e) (sq_nonneg _)) ?_
  rw [← sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h.influence_sum a) (by positivity)) (sq_nonneg _)) ?_
  field_simp
  exact le_rfl

lemma Neighbors.tail (h : Neighbors N D) (a : Test ψ D) (hh : H^2 + 1 ≤ D / 40) :
    mean (weight (fun _ : E => coin (1 / D ^ 2)))
      (fun x => if ¬ 1 / D ^ 3 ≤ gain N ψ x then 1 else 0) ≤ 2 * exp (-(H ^ 2)) := by
  have hp : 1 ≤ D := by linarith only [h.size]
  let p := 1 / D ^ 2
  have hw (b) : 0 ≤ coin p b := by
    exact coin_pos (by unfold p; positivity) (by
      unfold p
      rw [div_le_iff₀ (by positivity), one_mul]
      exact one_le_pow₀ hp) b
  have hs : ∑ b, coin p b = 1 := coin_sum _
  have ht (i) (_ : i ∈ trials N ψ) : D ^ 3 * influence N ψ i ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (h.influence_le a i).2 (by positivity)) ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ hp (by decide)
  refine difference_tail (p := fun _ : E => coin p) (a := fun _ => false)
    (q := fun _ => 1) (fun _ => hw) (fun _ => hs)
    (fun _ => trivial_baseline _ _ hw hs) (h.read a) (h.changes a) (by positivity) ht
    (u := 1 / (40 * D ^ 2)) ?_ _ ?_
  · rw [show D ^ 3 * (1 / (40 * D ^ 2)) = D / 40 by field_simp]
    exact (add_le_add_left (h.squares a) _).trans hh
  · intro x hx
    apply le_trans _ (neg_le_abs _)
    have hl : 1 / D ^ 3 ≤ 1 / (40 * D ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h.size (sq_nonneg D)]
    have he := h.expectation a
    unfold p
    have hu := le_of_not_ge hx
    rw [show 1 / (20 * D ^ 2) = 2 * (1 / (40 * D ^ 2)) by ring] at he
    linarith only [he, hl, hu]

end LinearArboricity.Transfer
