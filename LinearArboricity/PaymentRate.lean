import LinearArboricity.PaymentTrace
import LinearArboricity.WaitingScale

/-! The separation cost in (k0k1) and the cumulative exposure in
§10.4. The exponential bound exp(x) ≥ x gives a summable quadratic
times the geometric decay of the stage costs. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Payment

variable {d i j : ℕ} {w : ℝ}

noncomputable def dyadicBelow (x : ℝ) : ℕ := 2 ^ Nat.log 2 ⌊x⌋₊

lemma dyadic_bounds {x : ℝ} (h : 1 ≤ x) :
    (dyadicBelow x : ℝ) ≤ x ∧ x < 2 * dyadicBelow x := by
  have hx : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr h
  have hd : dyadicBelow x ≤ ⌊x⌋₊ := Nat.pow_log_le_self _ hx.ne'
  have hu : ⌊x⌋₊ < 2 * dyadicBelow x := by
    unfold dyadicBelow
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  exact ⟨(Nat.cast_le.mpr hd).trans (Nat.floor_le (zero_le_one.trans h)),
    (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hu)⟩

noncomputable def exponent (i : ℕ) := (1:ℝ)/4 + 1 / (i + 4)

noncomputable def sep (w : ℝ) (i : ℕ) := dyadicBelow (w ^ exponent i)

lemma dyadic (w : ℝ) (i : ℕ) : Stage.Dyadic (sep w i) := ⟨_,rfl⟩

lemma sep_bounds (hw : 1 < w) (i : ℕ) :
    (sep w i : ℝ) ≤ w ^ exponent i ∧ w ^ exponent i < 2 * sep w i :=
  dyadic_bounds (Real.one_le_rpow hw.le (by unfold exponent; positivity))

lemma budget (hw : 1 < w) (hd : w ≤ log d) (i : ℕ) : Waiting.Budget d w (sep w i) := by
  refine ⟨hw,hd,by exact_mod_cast (dyadic w i).pos, (sep_bounds hw i).1.trans ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le hw.le
  unfold exponent
  have hh : (4:ℝ) ≤ i+4 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  linarith only [one_div_le_one_div_of_le (by norm_num) hh]

noncomputable def poly (j : ℕ) := ((j:ℝ) + 4) * (j + 5)

lemma gap (h : j < i) : 1 / poly j ≤ exponent j - exponent i := by
  have hi : (j:ℝ) + 5 ≤ i+4 := by
    have hh : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith only [hh]
  have he : 1 / poly j = 1 / ((j:ℝ)+4) - 1 / ((j:ℝ)+5) := by
    unfold poly
    field_simp
    ring
  rw [he,exponent,exponent]
  linarith only [one_div_le_one_div_of_le (by positivity) hi]

lemma sep_ratio (hw : 1 < w) (h : j < i) :
    (sep w i : ℝ) * log w ≤ 2 * poly j * sep w j := by
  have hp := Real.log_pos hw
  have hx := zero_lt_one.trans hw
  have hh : log w / poly j ≤ w ^ exponent j / w ^ exponent i := by
    rw [← Real.rpow_sub hx, Real.rpow_def_of_pos hx]
    have he := mul_le_mul_of_nonneg_left (gap h) hp.le
    rw [← mul_div_assoc, mul_one] at he
    linarith only [he,Real.add_one_le_exp (log w * (exponent j - exponent i))]
  have hh' := (div_le_div_iff₀ (by unfold poly; positivity)
    (Real.rpow_pos_of_pos hx _)).mp hh
  have hn : 0 ≤ poly j := by unfold poly; positivity
  linarith only [hh', mul_le_mul_of_nonneg_right (sep_bounds hw i).1 hp.le,
    mul_le_mul_of_nonneg_right (sep_bounds hw j).2.le hn]

noncomputable def tailBound (j : ℕ) := decay j * (4 * (j:ℝ)^2 + 60*j + 272)

lemma geometric_cost (n : ℕ) : ∑ j ∈ range n, decay j * poly j ≤ 272 := by
  have he : ∑ j ∈ range n, decay j * poly j = tailBound 0 - tailBound n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      unfold tailBound decay poly
      rw [pow_succ _ n, Nat.cast_add, Nat.cast_one]
      ring
  rw [he]
  have hh : tailBound 0 = 272 := by norm_num [tailBound,decay]
  rw [hh]
  exact sub_le_self _ (by unfold tailBound decay; positivity)

noncomputable def fee (d : ℕ) (w : ℝ) (i : ℕ) := rate d i (sep w i)

lemma fee_pos (hw : 1 < w) (hd : w ≤ log d) (i : ℕ) : 0 < fee d w i := by
  have hh := budget hw hd i
  have hs := hh.positive_cost
  have hp := hh.positive_log
  unfold fee rate decay
  positivity

theorem cumulative (hw : 1 < w) (hd : w ≤ log d) (hi : (i:ℝ) ≤ 4 * log d) :
    (sep w i : ℝ) * ∑ j ∈ range i, fee d w j ≤ 548 / log w := by
  have hp := Real.log_pos hw
  have hl := (budget hw hd i).positive_log
  have hh : (sep w i : ℝ) * (∑ j ∈ range i, decay j / sep w j) * log w ≤ 544 := by
    rw [mul_sum, sum_mul]
    refine le_trans (b := ∑ j ∈ range i, 2 * (decay j * poly j))
      (sum_le_sum fun j hj => ?_) ?_
    · have hpos := (budget hw hd j).positive_cost
      have ha := mul_le_mul_of_nonneg_left (sep_ratio hw (mem_range.mp hj))
        (by unfold decay; positivity : 0 ≤ decay j)
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hpos]
      linarith only [ha]
    · rw [← mul_sum]
      linarith only [geometric_cost i]
  have hi' : (sep w i : ℝ) ≤ log d :=
    (budget hw hd i).sep.trans ((Real.rpow_le_self_of_one_le hw.le (by norm_num)).trans hd)
  have hc : log w ≤ log d := by
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans hw), hd]
  have hb : (sep w i : ℝ) * (i * (1 / log d ^ 3)) * log w ≤ 4 := by
    rw [← mul_div_assoc, mul_one, ← mul_div_assoc, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    exact (mul_le_mul (mul_le_mul hi' hi (by positivity) hl.le) hc hp.le
      (by positivity)).trans (le_of_eq (by ring))
  unfold fee rate
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, le_div_iff₀ hp]
  linarith only [hh,hb]

end LinearArboricity.Payment
