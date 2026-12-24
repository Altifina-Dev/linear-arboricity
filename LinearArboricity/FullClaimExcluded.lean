import LinearArboricity.PaymentExcluded

/-! Claim on excluded vertices in §10. Keep the two powers of Λ₄
in the intermediate estimates, also in the small-expander case. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {d k : ℕ} {T : Task V k}
    {q t ε K ι : ℝ} {X S : Finset V}

namespace Task.Data

variable (h : T.Data d q t ε K ι X) (hd : Pool.Large d)

include hd in
private lemma square_scale : 4 * √(L4 d) * L3 d ^ 2 ≤ L4 d := by
  have hz : 4 ≤ L3 d := by linarith only [hd.regular.scale,three_lower hd]
  have hs : L3 d ^ 3 ≤ √(L4 d) := by
    refine le_sqrt_of_sq_le ?_
    rw [← pow_mul]
    exact power_three hd (by decide)
  have ht := mul_le_mul_of_nonneg_right hz
    (show 0 ≤ √(L4 d)*L3 d ^ 2 by positivity)
  have hh := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (L4 d))
  linarith only [ht,hh,Real.sq_sqrt hd.pos.le]

include h hd

private lemma fourth_below_order : L4 d ≤ (verts T.J).card := by
  refine le_trans ?_ ((h.expander.lower hd.regular).trans (h.toShape.weight_upper hd))
  rw [le_div_iff₀ (pow_pos hd.regular.pos _)]
  exact (mul_le_mul_of_nonneg_left ((power_two hd (by decide : 24 ≤ 5000)).trans
    (by simpa using power_three hd (by decide : 1 ≤ 5000))) hd.pos.le).trans
    ((sq _).ge.trans (power_four hd (by decide)))

private lemma bulk_sharp : 2 * √(L4 d) * L3 d * bulk d k ≤ (d:ℝ) := by
  have hz := hd.regular.pos.trans_le (three_lower hd)
  have hp := hd.pos
  have he : 16 ≤ L2 d ^ 2 * ((k:ℝ) / L4 d) :=
    hd.regular.scale.trans ((show L2 d ≤ L2 d^2 by
      simpa using pow_le_pow_right₀ hd.regular.one (by decide : 1 ≤ 2)).trans
      (le_mul_of_one_le_right (sq_nonneg _) ((one_le_div hp).mpr (minimum_four hd h.stages))))
  have hb : bulk d k ≤ 2 * (L3 d * ((k:ℝ) / L4 d)) := by
    unfold bulk
    linarith only [he,mul_le_mul_of_nonneg_right (power_two hd (by decide : 2 ≤ 5000))
      (show 0 ≤ (k:ℝ) / L4 d by positivity)]
  have hs := mul_le_mul_of_nonneg_right (square_scale hd)
    (show 0 ≤ (k:ℝ) / L4 d by positivity)
  rw [← mul_div_assoc (L4 d),mul_div_cancel_left₀ _ hp.ne'] at hs
  refine le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) ?_
  linarith only [hs,(Nat.cast_le (α := ℝ)).mpr h.size]

private lemma drift_sharp : 2 * √(L4 d) * L3 d * (k * L2 d ^ 600 + (k:ℝ)) ≤
    d * ((verts T.J).card:ℝ) := by
  have hz := hd.regular.pos.trans_le (three_lower hd)
  have ht : k * L2 d ^ 600 + (k:ℝ) ≤ 2 * k * L3 d := by
    linarith only [mul_le_mul_of_nonneg_left (power_two hd (by decide : 600 ≤ 5000))
      (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left (hd.regular.one.trans (three_lower hd))
        (Nat.cast_nonneg (α := ℝ) k)]
  refine le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
  refine le_trans (b := (k:ℝ) * (4 * √(L4 d) * L3 d ^ 2)) (le_of_eq (by ring))
    (mul_le_mul (Nat.cast_le.mpr h.size) ((square_scale hd).trans (h.fourth_below_order hd))
      (by positivity) (Nat.cast_nonneg _))

lemma variance_sharp (hs : S ⊆ verts T.J) :
    (∑ c, (∑ v ∈ S, T.center d c v)^2) ≤
      S.card * (d * ((verts T.J).card:ℝ) / (L3 d * √(L4 d))) := by
  have ht := hd.regular.pos.trans_le (three_lower hd)
  have hp := hd.pos
  have hb : 0 ≤ bulk d k := by unfold bulk; positivity
  have ht' := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr (card_le_card hs))
    (show 0 ≤ 2 * √(L4 d) * L3 d * bulk d k by positivity)
  have hu := mul_le_mul_of_nonneg_right (h.bulk_sharp hd)
    (Nat.cast_nonneg (α := ℝ) (verts T.J).card)
  rw [square_sum]
  refine (sum_le_sum (s := S) fun u _ => h.row_sum hd u S).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  linarith only [ht',hu,h.drift_sharp hd]

private lemma second_bound :
    ((verts T.J).card:ℝ) * L3 d ^ 2 / √(L4 d) ≤
      L4 d ^ (-(1:ℝ)/3) * weight d T.J := by
  have hz := hd.regular.pos.trans_le (three_lower hd)
  have hp := hd.pos
  have hs : L3 d ^ 3 ≤ L4 d ^ ((1:ℝ)/6) := by
    have hu := Real.rpow_le_rpow (pow_nonneg hz.le _)
      (power_three hd (by decide : 18 ≤ 5000)) (by norm_num : (0:ℝ) ≤ 1/6)
    rw [← Real.rpow_natCast_mul hz.le,show ((18:ℕ):ℝ)*(1/6) = (3:ℕ) by norm_num,
      Real.rpow_natCast] at hu
    exact hu
  rw [Real.sqrt_eq_rpow,div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
  have hb : L2 d^12 * L3 d^2 ≤ L4 d ^ ((1:ℝ)/6) := by
    exact (mul_le_mul_of_nonneg_right (power_two hd (by decide : 12 ≤ 5000))
      (sq_nonneg _)).trans (by simpa only [show (3:ℕ) = 2+1 by decide,pow_succ,
        mul_comm] using hs)
  have hw := (h.toShape.weight_pos hd).le
  refine (mul_le_mul_of_nonneg_right (h.toShape.weight_lower hd) (sq_nonneg _)).trans ?_
  rw [mul_assoc, mul_comm (L4 d ^ (-(1:ℝ)/3)),mul_assoc,← Real.rpow_add hp,
    show (-(1:ℝ)/3) + 1/2 = 1/6 by norm_num]
  exact mul_le_mul_of_nonneg_left hb hw

/-- The excluded set is defined by the exact centered-cost test. -/
theorem excluded_sharp (he : K * ε ≤ 1) :
    let N := ((verts T.J).card:ℝ)
    let B := N * L3 d ^ 2 * L4 d ^ (-(1:ℝ)/2)
    ((T.excluded d).card:ℝ) ≤ B ∧ B ≤ L4 d ^ (-(1:ℝ)/3) * weight d T.J := by
  dsimp only
  rw [neg_div,Real.rpow_neg hd.pos.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
  refine ⟨?_,h.second_bound hd⟩
  let S := T.excluded d
  let w := weight d T.J
  let z := L3 d
  have hw : 0 < w := h.toShape.weight_pos hd
  have hz : 0 < z := hd.regular.pos.trans_le (three_lower hd)
  have hp : (0:ℝ) < d := zero_lt_one.trans hd.regular.degree
  have hf := hd.pos
  rcases S.eq_empty_or_nonempty with h0 | hS
  · rw [show T.excluded d = ∅ from h0,card_empty,Nat.cast_zero]
    positivity
  have hsmall : T.Small d := (mem_filter.mp hS.choose_spec).2.1
  have hs : S ⊆ verts T.J := filter_subset _ _
  have hx : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  let a (c : Fin k) := ∑ v ∈ S, T.center d c v
  have ha : S.card * (w/z) ≤ ∑ c, T.cost c * a c := by
    unfold a
    simp_rw [mul_sum]
    rw [sum_comm]
    have hh := sum_le_sum (s := S) (fun v hv => (mem_filter.mp
      (show v ∈ T.excluded d from hv)).2.2.le)
    rwa [sum_const,nsmul_eq_mul] at hh
  have hh : (S.card * (w/z))^2 ≤
      (z*w/d*w) * (S.card * (d*((verts T.J).card:ℝ) / (z * √(L4 d)))) :=
    (pow_le_pow_left₀ (by positivity) ha 2).trans
      ((sum_mul_sq_le_sq_mul_sq univ (fun c => (T.cost c : ℝ)) a).trans
        (mul_le_mul (h.cost_sq hd hsmall he) (h.variance_sharp hd hs)
          (sum_nonneg fun c _ => sq_nonneg _) (by positivity)))
  change (S.card:ℝ) ≤ _ * z ^ 2 / _
  apply le_of_mul_le_mul_left _ (show 0 < S.card * (w/z)^2 by positivity)
  calc
    _ = (S.card * (w/z))^2 := by ring
    _ ≤ _ := hh
    _ = _ := by field_simp

end Task.Data
end LinearArboricity.Payment
