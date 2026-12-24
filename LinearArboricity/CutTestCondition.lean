import LinearArboricity.CutTestIndependent
import Mathlib.Data.Nat.Choose.Sum

/-!
# Conditioning a Bernoulli set on its cardinality

The ratio of consecutive terms changes direction at the integer mean.
This bounds the loss in passing to a uniform set of the prescribed size.
-/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cut

open Sampling LocalLemma

variable {α B : ℝ} {n m k : ℕ} {U : Type*}

private noncomputable def term (α : ℝ) (n k : ℕ) :=
  α^k * (1-α)^(n-k) * n.choose k

private theorem adjacent (hk : k < n) (hm : α * n = m) :
    (term α n (k+1) - term α n k) * (k+1) =
      (α^k * (1-α)^(n-(k+1)) * n.choose k) * ((m:ℝ) + α - (k+1)) := by
  have hc : (n.choose (k+1) : ℝ) * (k + 1) = (n.choose k : ℝ) * (n - (k:ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk.le]
      using congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
  unfold term
  rw [sub_mul, mul_assoc _ (n.choose (k+1) : ℝ), hc, pow_succ,
    show n-k = n-(k+1)+1 by omega, pow_succ, ← hm]
  ring

private theorem mode (ha : 0 ≤ α) (ha' : α ≤ 1) (hm : α * n = m) (hm' : m ≤ n)
    (hk : k ≤ n) : term α n k ≤ term α n m := by
  have hn (i : ℕ) : 0 ≤ α^i * (1-α)^(n-(i+1)) * n.choose i :=
    mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg (sub_nonneg.mpr ha') _))
      (Nat.cast_nonneg _)
  rcases le_total k m with h | h
  · have aux (i : ℕ) (hi : k ≤ i) (hi' : i ≤ m) : term α n k ≤ term α n i := by
      induction i, hi using Nat.le_induction with
      | base => exact le_rfl
      | succ i _ ih =>
        refine (ih (by omega)).trans ?_
        rw [← sub_nonneg]
        refine nonneg_of_mul_nonneg_left ?_ (by positivity : 0 < (i:ℝ) + 1)
        rw [adjacent (by omega : i < n) hm]
        have hj : (i:ℝ) + 1 ≤ m := by exact_mod_cast hi'
        exact mul_nonneg (hn _) (by linarith)
    exact aux _ h le_rfl
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      refine le_trans ?_ (ih (by omega))
      rw [← sub_nonpos]
      refine nonpos_of_mul_nonpos_left ?_ (by positivity : 0 < (k:ℝ) + 1)
      rw [adjacent hk hm]
      have hj : (m:ℝ) ≤ k := by exact_mod_cast h
      exact mul_nonpos_of_nonneg_of_nonpos (hn _) (by linarith)

theorem integer_mean (ha : 0 ≤ α) (ha' : α ≤ 1) (hm : α * n = m) (hm' : m ≤ n) :
    1 ≤ (n + 1:ℝ) * (α^m * (1-α)^(n-m) * n.choose m) := by
  calc
    1 = (α + (1-α))^n := by rw [add_sub_cancel, one_pow]
    _ = ∑ k ∈ range (n+1), term α n k := add_pow _ _ _
    _ ≤ ∑ _k ∈ range (n+1), term α n m :=
      sum_le_sum fun _ hk ↦ mode ha ha' hm hm' (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one, term]

noncomputable def bits (S : Finset U) (u : U) : Bool := decide (u ∈ S)

theorem bits_injective : Function.Injective (bits (U := U)) := by
  intro S T h
  ext u
  simpa [bits] using congrFun h u

variable [Fintype U]

theorem bits_weight (α : ℝ) (S : Finset U) :
    weight (fun _ : U ↦ coin α) (bits S) = α^S.card * (1-α)^(Fintype.card U-S.card) := by
  simp only [weight, bits, coin, decide_eq_true_eq]
  rw [prod_ite, show univ.filter (fun u ↦ u ∈ S) = S by ext; simp,
    show univ.filter (fun u ↦ u ∉ S) = Sᶜ by ext; simp, prod_const, prod_const, card_compl]

theorem condition_size (ha : 0 ≤ α) (ha' : α ≤ 1) (hm : α * Fintype.card U = m)
    (hm' : m ≤ Fintype.card U) (F : (U → Bool) → ℝ) (hn : ∀ x, 0 ≤ F x)
    (hb : mean (weight (fun _ : U ↦ coin α)) F ≤ B) :
    (∑ S ∈ powersetCard m (univ : Finset U), F (bits S)) ≤
      ((Fintype.card U).choose m : ℝ) * ((Fintype.card U + 1:ℝ) * B) := by
  let n := Fintype.card U
  let A := powersetCard m (univ : Finset U)
  let p := fun _ : U ↦ coin α
  have hl : α^m * (1-α)^(n-m) * (∑ S ∈ A, F (bits S)) ≤ B := by
    calc
      _ = ∑ S ∈ A, weight p (bits S) * F (bits S) := by
        rw [mul_sum]
        refine sum_congr rfl fun S hS ↦ ?_
        rw [show weight p (bits S) = _ from bits_weight α S, (mem_powersetCard.mp hS).2]
      _ = ∑ x ∈ A.image bits, weight p x * F x := by rw [sum_image bits_injective.injOn]
      _ ≤ mean (weight p) F := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ ↦ mul_nonneg (prod_nonneg fun _ _ ↦ coin_pos ha ha' _) (hn _)
      _ ≤ _ := hb
  have hu := integer_mean ha ha' hm hm'
  have hv := sum_nonneg (s := A) (fun S _ ↦ hn (bits S))
  exact le_trans (le_mul_of_one_le_left hv hu) (by
    linarith only [mul_le_mul_of_nonneg_left hl
      (show 0 ≤ ((Fintype.card U).choose m : ℝ) * (Fintype.card U + 1:ℝ) by positivity)])

end LinearArboricity.Cut
