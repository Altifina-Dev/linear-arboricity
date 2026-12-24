import LinearArboricity.SamplingScale

/-! Simultaneous one-sided concentration under sparse overlap in §4. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Sampling

open LocalLemma

variable {I J : Type*} [Fintype I] [Fintype J] {d : ℕ} {θ : ℝ}

/-- Select a common set of inputs. Rows marked true require an upper bound.
Other rows require a lower bound. -/
theorem reserve_low (hθ : 0 < θ) (hθ' : θ < 1 / 10) (hd : 32 ≤ d)
    (w : I → J → ℝ) (n : I → ℝ) (upper : I → Bool)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 4) (hu : ∀ i, ∑ j, w i j ≤ 2 * n i)
    (hl : ∀ i, upper i = false → 9/10 * n i ≤ ∑ j, w i j)
    (hn : ∀ i, 0 ≤ n i) (htail : ∀ i, 8 * log d ≤ θ ^ 2 * n i / 1000000)
    (hr : ∀ i, (univ.filter fun j => w i j ≠ 0).card ≤ 2 * d ^ 3)
    (hc : ∀ j, (univ.filter fun i => w i j ≠ 0).card ≤ 4 * d ^ 3) :
    ∃ x : J → Bool, ∀ i, if upper i then (∑ j, if x j then w i j else 0) ≤ θ / 20 * n i
      else θ / 200 * n i ≤ ∑ j, if x j then w i j else 0 := by
  let row i := univ.filter fun j => w i j ≠ 0
  let col j := univ.filter fun i => w i j ≠ 0
  let N i := (row i).biUnion col
  let bad i := fails (w i) θ (n i) (upper i)
  have he : (32 : ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0 : ℝ) < d := by linarith
  have hs : (32 : ℝ) ≤ (d : ℝ)^2 := by nlinarith
  have ha (i) : (N i).card * (2 / (d : ℝ)^8) ≤ 1 / 2 := by
    have hh : (N i).card ≤ 2 * d ^ 3 * (4 * d ^ 3) := by
      refine card_biUnion_le.trans ((sum_le_sum (s := row i) (fun j _ => hc j)).trans ?_)
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hr i)
    have hh' : ((N i).card : ℝ) ≤ 2 * (d : ℝ)^3 * (4 * (d : ℝ)^3) := by exact_mod_cast hh
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hh', mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ (d : ℝ)^6 by positivity)]
  have hb : (2 : ℝ) / (d : ℝ)^8 < 1 := by
    have hv := pow_le_pow_right₀ (by linarith : 1 ≤ (d : ℝ)) (by decide : 2 ≤ 8)
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have read (i) (x y : J → Bool) (eq : ∀ j ∈ row i, x j = y j) : bad i x ↔ bad i y := by
    have h : draws (w i) x = draws (w i) y := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : w i j = 0
      · simp [hj]
      · rw [eq j (mem_filter.mpr ⟨mem_univ _, hj⟩)]
    unfold bad fails
    rw [h]
  have off (i k) (_ : i ≠ k) (h : i ∉ N k) : Disjoint (row i) (row k) := by
    refine disjoint_left.mpr fun j hi hk => h (mem_biUnion.mpr ⟨j, hk, ?_⟩)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  have hp (i) : mean (weight (fun _ : J => coin (θ / 50)))
      (fun x => if bad i x then 1 else 0) ≤ 2 / (d : ℝ)^8 / 2 := by
    rw [show (2 : ℝ) / (d : ℝ)^8 / 2 = 1 / (d : ℝ)^8 by ring]
    exact (fail_bound (w i) (hw i) hθ hθ' (hn i) (upper i) (hu i) (hl i)).trans
      (by
        have heq : exp (8 * log d) = (d : ℝ)^8 := by
          rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hd']
        rw [← heq, one_div, ← exp_neg, exp_le_exp]
        linarith only [htail i])
  obtain ⟨x, hx⟩ := avoid (fun _ : J => coin (θ / 50))
    (fun _ => coin_pos (by positivity) (by linarith)) (fun _ => coin_sum _) bad row read
    N off _ (by positivity) hb ha hp
  exact ⟨x, fun i => not_not.mp (hx i)⟩

theorem reserve (hθ : 0 < θ) (hθ' : θ < 1 / 10) (hd : Large θ d)
    (w : I → J → ℝ) (n : I → ℝ) (upper : I → Bool)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 4) (hu : ∀ i, ∑ j, w i j ≤ 2 * n i)
    (hl : ∀ i, upper i = false → 9/10 * n i ≤ ∑ j, w i j)
    (hn : ∀ i, (Real.log d)^201 ≤ n i)
    (hr : ∀ i, (univ.filter fun j => w i j ≠ 0).card ≤ 2 * d ^ 3)
    (hc : ∀ j, (univ.filter fun i => w i j ≠ 0).card ≤ 4 * d ^ 3) :
    ∃ x : J → Bool, ∀ i, if upper i then (∑ j, if x j then w i j else 0) ≤ θ / 20 * n i
      else θ / 200 * n i ≤ ∑ j, if x j then w i j else 0 := by
  refine reserve_low hθ hθ' hd.degree w n upper hw hu hl ?_ ?_ hr hc
  · intro i
    exact le_trans (pow_nonneg (by linarith [hd.log_bound] : 0 ≤ log d) _) (hn i)
  · intro i
    exact hd.tail.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hn i) (sq_nonneg θ)) (by norm_num))

end LinearArboricity.Sampling
