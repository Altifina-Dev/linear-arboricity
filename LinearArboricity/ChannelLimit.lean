import LinearArboricity.ChannelFees

/-! The group count and the normalized mass bound suffice for
the total charge, without a separate estimate on the order of the body. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

variable {l a} {z : Arc V I U → ℤ} {B : Node V J I C → ℤ}

open Fragments Body Payment

theorem two_fees {d : ℕ} {a w : ℝ} (hd : 8 ≤ (d : ℝ))
    (ha : a ≤ 4*d*w + 4*d) :
    (⌈a / (d:ℝ)^3⌉₊ : ℝ) ≤ 2*max 1 (w / d) := by
  let m := max 1 (w / d)
  have h₁ : 1 ≤ m := le_max_left _ _
  have hp : (0:ℝ) < d := by linarith
  have h₂ : w ≤ m*d := (div_le_iff₀ hp).mp (le_max_right _ _)
  have h₃ : 1 ≤ m*d := one_le_mul_of_one_le_of_one_le h₁ (by linarith)
  have hm : 0 ≤ m := zero_le_one.trans h₁
  have hx : a / (d:ℝ)^3 ≤ m := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [ha,mul_le_mul_of_nonneg_left h₂ hp.le,mul_le_mul_of_nonneg_left h₃ hp.le,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ m*d^2 by positivity)]
  rcases le_total (a / (d:ℝ)^3) 0 with h|h
  · rw [Nat.ceil_eq_zero.mpr h,Nat.cast_zero]
    exact mul_nonneg (by norm_num) hm
  · exact (Nat.ceil_lt_add_one h).le.trans (by change _ ≤ 2*m; linarith only [hx,h₁])

omit [Fintype C] [Fintype J] in
theorem fee_bound {d : ℕ} (h : Fee (pos l a false) (pos l a true) hub d B)
    (j : J) {w k : ℝ} (hd : 8 ≤ (d : ℝ)) (hw : 0 ≤ w)
    (hk : 1 ≤ k) (hc : Fintype.card I * k ≤ (d : ℝ))
    (ht : ∀ i, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*k*w) :
    ∑ i, fee B j i ≤ 2*max 1 (w / d) := by
  apply (fee_total h j).trans
  apply two_fees hd
  rw [tag_count]
  apply add_le_add
  · have hh := sum_le_sum (s := univ) (fun i _ => ht i)
    rw [sum_const,card_univ,nsmul_eq_mul] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hc hw]
  · gcongr
    exact Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) hk).trans hc)

end LinearArboricity.Channel
