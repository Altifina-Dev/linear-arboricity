import LinearArboricity.WaitingDirections

/-! A logarithmic growth estimate. At a fixed head, average over the
possible incoming edges and use the forward label sets. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Directions

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {s n L : ℕ}
    {x y : V} {S : Finset V}

omit [Fintype V] in
lemma log_sum (S : Finset V) (f : V → ℝ) (t : ℝ)
    (hs : 0 < (S.card : ℝ)) (hf : ∀ v ∈ S, 0 < f v)
    (ht : 0 < t) (h : ∑ v ∈ S, f v ≤ t) :
    (∑ v ∈ S, log (f v)) + S.card * log S.card ≤ S.card * log t := by
  have he (v) (hv : v ∈ S) :
      log (f v) + log S.card - log t ≤ ((S.card : ℝ)/t)*f v - 1 := by
    have hu := Real.log_le_sub_one_of_pos (mul_pos (div_pos hs ht) (hf v hv))
    rw [Real.log_mul (div_pos hs ht).ne' (hf v hv).ne', Real.log_div hs.ne' ht.ne'] at hu
    linarith only [hu]
  have hh := sum_le_sum he
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hh
  have hu := mul_le_mul_of_nonneg_left h (div_pos hs ht).le
  rw [div_mul_cancel₀ _ ht.ne'] at hu
  linarith only [hu,hh]

omit [Fintype V] in
lemma average (S : Finset V) (f g : V → ℝ) (hs : (2 : ℝ) ≤ S.card)
    (h : ∀ x ∈ S, (∑ y ∈ S.erase x, f y) + ((S.card : ℝ) - 1) * log (S.card - (1 : ℝ)) ≤
      ((S.card : ℝ) - 1) * g x) :
    (∑ y ∈ S, f y) + ((S.card : ℝ)-2)/2 ≤ ∑ y ∈ S, g y := by
  let D := (S.card : ℝ)
  let A := ∑ y ∈ S, f y
  have he (x) (hx : x ∈ S) :
      A - f x + (D - 1)*log (D - 1) ≤ (D - 1)*g x := by
    have hh := h x hx
    unfold A D
    rw [← sum_erase_eq_sub hx]
    exact hh
  have ht := sum_le_sum he
  rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, ← mul_sum] at ht
  change D*A - A + D*((D-1)*log (D-1)) ≤ _ at ht
  have hp : (D-2)/2 ≤ D*log (D-1) := by
    have h2 : (2 : ℕ) ≤ S.card := by exact_mod_cast hs
    rcases h2.eq_or_lt with h2 | h2
    · norm_num [D, ← h2]
    · have h3 : 3 ≤ D := by unfold D; exact_mod_cast (show 3 ≤ S.card by omega)
      have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (show 2 ≤ D-1 by linarith)
      have hu := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
      rw [Real.log_inv] at hu
      have hh' : 1/2 ≤ log (D-1) := by linarith only [hu,hh]
      linarith only [mul_le_mul_of_nonneg_left hh' (show 0 ≤ D by linarith)]
  have hd : 0 < D-1 := by unfold D; linarith only [hs]
  change A + (D-2)/2 ≤ _
  apply le_of_mul_le_mul_left _ hd
  linarith only [ht, mul_le_mul_of_nonneg_left hp hd.le]

end LinearArboricity.Terminal.Directions
