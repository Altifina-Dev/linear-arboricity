import LinearArboricity.Sufficient

/-! Margins for tests on the outgoing edges in a fixed orientation and
on positions at one copy. We use the same stronger margin for both
types of copy count in both experiments. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Splitting
open LocalLemma Sampling

universe u

variable {J : Type u} [Fintype J] {I : Type u} [Fintype I]
    {p a t c b v : ℝ} {w : J → ℝ} {S : Finset J}

noncomputable def orientMargin (x n : ℝ) := n / (2*x^2) + x^199/2
noncomputable def copyMargin (x n : ℝ) := n / (2*x^504)

variable {x n : ℝ}

omit [Fintype J] in
theorem orientation (hx : 16 ≤ x) (S : Finset J) :
    Test (x^60) S (fun _ => 1) (orientMargin x S.card) := by
  have hp : 0 < x := by linarith
  have ho : 1 ≤ x := by linarith
  have hh : 16*x^62 ≤ x^199 := by
    refine le_trans (mul_le_mul_of_nonneg_right hx (by positivity)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ ho (by decide)
  apply count_test (by positivity)
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    have ht := pow_le_pow_right₀ ho (show 60 ≤ 62 by decide)
    linarith only [ht,hh,show 0 ≤ x^62 by positivity]
  · unfold orientMargin
    apply le_trans (b := 2 * ((S.card : ℝ)/(2*x^2)) * (x^199/2))
    · field_simp
      have hr : 8 ≤ x^137 := (show 8 ≤ x by linarith).trans (by
        simpa using pow_le_pow_right₀ ho (show 1 ≤ 137 by decide))
      linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) S.card)]
    · nlinarith only [sq_nonneg ((S.card : ℝ)/(2*x^2)),sq_nonneg (x^199/2)]

omit [Fintype J] in
theorem copy (hx : 16 ≤ x) (hn : x^1100 ≤ n) (S : Finset J)
    (hs : (S.card : ℝ) ≤ n) : Test (x^60) S (fun _ => 1) (copyMargin x n) := by
  have hp : 0 < x := by linarith
  have ho : 1 ≤ x := by linarith
  have hh (k : ℕ) (hk : k+1 ≤ 1100) : 16*x^k ≤ n := by
    refine le_trans (mul_le_mul_of_nonneg_right hx (by positivity)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ ho hk).trans hn
  apply count_test (by positivity)
  · unfold copyMargin
    rw [le_div_iff₀ (by positivity)]
    linarith only [hh 564 (by decide),show 0 ≤ x^564 by positivity]
  · have hn' := (pow_pos hp 1100).le.trans hn
    unfold copyMargin
    apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*x^60))
    rw [div_pow,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (hh 1068 (by decide)) hn']

end LinearArboricity.Splitting
