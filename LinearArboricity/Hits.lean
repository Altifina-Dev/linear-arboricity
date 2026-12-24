import LinearArboricity.CoinMargins
import LinearArboricity.Experiments

/-! Interpretation of a centered count for either child. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Splitting
open LocalLemma Sampling

universe u

variable {J : Type u} [Fintype J] {I : Type u} [Fintype I]
    {p a t c b v : ℝ} {w : J → ℝ} {S : Finset J}

open Potential

noncomputable def hits (S : Finset J) (z : J → Bool) (i : Bool) :=
  ((S.filter fun j => z j = i).card : ℝ)

omit [Fintype J] in
theorem hit_dev (p : ℝ) (S : Finset J) (z : J → Bool) (i : Bool) :
    |hits S z i - share p i * S.card| = |centered p S (fun _ => 1) z| := by
  have he : centered p S (fun _ => 1) z = hits S z true - p * S.card := by
    unfold hits centered
    simp only [one_mul,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [mul_comm p]
  rw [he]
  cases i
  · have hh : hits S z false + hits S z true = S.card := by
      unfold hits
      rw [← Nat.cast_add]
      congr 1
      rw [card_filter,card_filter,← sum_add_distrib]
      conv_rhs => rw [show S.card = ∑ _j ∈ S, (1:ℕ) by simp]
      exact sum_congr rfl fun j _ => by cases z j <;> simp
    rw [show hits S z false - share p false * S.card = -(hits S z true - p * S.card)
      from by simp [share,coin]; linarith,abs_neg]
  · rfl

omit [Fintype J] in
theorem hits_nonneg (S : Finset J) (z : J → Bool) (i : Bool) : 0 ≤ hits S z i :=
  Nat.cast_nonneg _

theorem orient_le {x n : ℝ} (hx : 16 ≤ x) (hn : 0 ≤ n) :
    orientMargin x n ≤ n/x^2+x^199/2 := by
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_left hn (by positivity)
  linarith only [sq_nonneg x]

theorem copy_le {x n : ℝ} (hx : 16 ≤ x) (hn : 0 ≤ n) :
    copyMargin x n ≤ n/(2*x^2) := by
  apply div_le_div_of_nonneg_left hn (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by norm_num)

end LinearArboricity.Splitting
