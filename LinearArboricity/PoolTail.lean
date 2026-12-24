import LinearArboricity.PoolUnion

/-! Three tail bounds for degree tests, cuts, and the sparse last pool. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Pool

variable {I J : Type*} [Fintype I] [Fintype J] {p : I → ℝ} {a L t : ℝ} {n m : ℕ}

def Close (t L μ x : ℝ) : Prop := x ≤ μ + t / L ∧ μ - t / L ≤ x

lemma Law.close (h : Law p) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 4) (i : I)
    (hL : 1 ≤ L) (ht : 256 * L ^ 2 * log n ≤ t) (ha : p i * ∑ j, w j ≤ t) :
    chance p (fun x => ¬ Close t L (p i * ∑ j, w j) (draw w i x)) ≤ 2 * tiny n := by
  let s := 1 / (8 * L)
  let μ := p i * ∑ j, w j
  have hp : 0 < L := by linarith
  have hs : 0 < s := by unfold s; positivity
  have hs' : |s| ≤ 1 / 4 := by
    rw [abs_of_pos hs]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : 4 * s ^ 2 * t - s * (t / L) ≤ -(16 * log n) := by
    unfold s
    field_simp
    linarith only [ht]
  have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg s)
  rw [two_mul]
  unfold Close
  apply h.both
  · refine le_trans (h.tail w hw hs' i _ (s * (μ + t / L)) ?_) ?_
    · exact fun _ hx => mul_le_mul_of_nonneg_left (lt_of_not_ge hx).le hs.le
    · unfold μ tiny
      rw [exp_le_exp]
      linarith only [he, hb]
  · refine le_trans (h.tail w hw (show |-s| ≤ 1 / 4 by rwa [abs_neg]) i _
      (-s * (μ - t / L)) ?_) ?_
    · exact fun _ hx => mul_le_mul_of_nonpos_left (lt_of_not_ge hx).le (neg_nonpos.mpr hs.le)
    · unfold μ tiny
      rw [exp_le_exp]
      linarith only [he, hb]

lemma Law.cut (h : Law p) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 4) (i : I)
    (ha : 1024 * log n * m ≤ p i * ∑ j, w j) :
    chance p (fun x => ¬ (p i * ∑ j, w j) / 2 ≤ draw w i x) ≤ tiny n ^ m := by
  refine le_trans (h.tail w hw (by norm_num : |(-1 : ℝ) / 16| ≤ 1 / 4)
    i _ (-1 / 16 * ((p i * ∑ j, w j) / 2)) ?_) ?_
  · exact fun _ hx => mul_le_mul_of_nonpos_left (lt_of_not_ge hx).le (by norm_num)
  · rw [tiny, ← Real.exp_nat_mul, Real.exp_le_exp]
    linarith only [ha]

lemma Law.sparse (h : Law p) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 4) (i : I)
    (ha : p i * ∑ j, w j ≤ m) (hl : 1 ≤ log n) (hb : 1024 * log n ≤ a) :
    chance p (fun x => ¬ draw w i x ≤ a * m) ≤ tiny n ^ m := by
  refine le_trans (h.tail w hw (by norm_num : |(1 : ℝ) / 16| ≤ 1 / 4)
    i _ (1 / 16 * (a * m)) ?_) ?_
  · exact fun _ hx => mul_le_mul_of_nonneg_left (lt_of_not_ge hx).le (by norm_num)
  · rw [tiny, ← Real.exp_nat_mul, Real.exp_le_exp]
    linarith only [ha, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m), Nat.cast_nonneg (α := ℝ) m]

end LinearArboricity.Pool
