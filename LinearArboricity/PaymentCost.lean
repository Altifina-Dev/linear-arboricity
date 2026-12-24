import LinearArboricity.PaymentTrace

/-! Numerical consequences of the marks, defects, and terminal
bounds of §9. Small and large expanders use different estimates. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {C s : ℝ} {T : Task V k} {i : ℕ}

lemma first_power (h : Pool.Large d) {n : ℕ} (hn : n ≤ 5000) : L2 d ^ n ≤ d :=
  ((pow_le_pow_right₀ h.regular.one hn).trans h.separate).trans (four_le h)

lemma mass_bound (h : T.Shape d) (hd : Pool.Large d) :
    baseMass d T.J ≤ L2 d ^ 24 * weight d T.J / d := by
  have hp := zero_lt_one.trans hd.regular.degree
  have hw := h.weight_pos hd
  refine max_le ?_ (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hw.le (one_le_pow₀ hd.regular.one)) hp.le)
  rw [le_div_iff₀ hp, one_mul, mul_comm]
  exact (div_le_iff₀ (pow_pos hd.regular.pos _)).mp (h.expander.lower hd.regular)

structure Costs (d i k : ℕ) (s C : ℝ) : Prop where
  large : Pool.Large d
  low : 1 ≤ C
  high : C ≤ L2 d
  positive : 0 < s
  decrease : (k : ℝ) ≤ decay i * d

namespace Costs

variable (h : Costs d i k s C)
include h

lemma pos : 0 < C := zero_lt_one.trans_le h.low
lemma log : 0 < Real.log d := zero_lt_one.trans h.large.growth.log_degree

lemma scale_mass (hs : T.Shape d) :
    C * Real.log d * baseMass d T.J ≤ L2 d ^ 26 * weight d T.J / d := by
  have hd := h.large
  have hw := hs.weight_pos hd
  have hp := hd.regular.pos
  have hu := zero_lt_one.trans hd.regular.degree
  have hl : 0 ≤ baseMass d T.J := zero_le_one.trans (le_max_left _ _)
  have he := mul_le_mul h.high hd.log h.log.le hp.le
  refine (mul_le_mul he (mass_bound hs hd) hl (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma branch (hs : T.Shape d) :
    4 * (C * Real.log d * baseMass d T.J) ≤ L3 d * weight d T.J / d := by
  have hd := h.large
  have hp := hd.regular.pos
  have hw := hs.weight_pos hd
  have he : 4 * L2 d ^ 26 ≤ L3 d := by
    have hh := mul_le_mul_of_nonneg_right (show 4 ≤ L2 d by linarith only [hd.regular.scale])
      (pow_nonneg hp.le 26)
    linarith only [hh,power_two hd (by decide : 27 ≤ 5000)]
  refine (mul_le_mul_of_nonneg_left (h.scale_mass hs) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hw.le) (Nat.cast_nonneg _)

lemma tiny (hs : T.Shape d) :
    C * Real.log d * baseMass d T.J ≤ weight d T.J / Real.log d ^ 3 := by
  have hd := h.large
  have hp := hd.regular.pos
  have hw := hs.weight_pos hd
  have he : L2 d ^ 26 * Real.log d ^ 3 ≤ d := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.log.le hd.log 3)
      (pow_nonneg hp.le 26)).trans ?_
    rw [← pow_add]
    exact first_power hd (by decide)
  refine (h.scale_mass hs).trans ?_
  rw [div_le_div_iff₀ (zero_lt_one.trans hd.regular.degree) (pow_pos h.log _), mul_right_comm]
  exact mul_le_mul_of_nonneg_right he hw.le |>.trans_eq (mul_comm _ _)

lemma payment_bound (hs : T.Shape d) :
    k * weight d T.J / (d * s) ≤ decay i / s * weight d T.J := by
  have hs' := h.positive
  have hd := zero_lt_one.trans h.large.regular.degree
  have hw := hs.weight_pos h.large
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hs']
  linarith only [mul_le_mul_of_nonneg_right h.decrease (mul_nonneg hw.le hs'.le)]

lemma small (hs : T.Shape d) (hc : T.Charges d s C) (ht : T.Small d) :
    (∀ c, (T.cost c : ℝ) ≤ L3 d * weight d T.J / d) ∧
    ∑ c, (T.cost c : ℝ) ≤ (10 * C) * weight d T.J * rate d i s := by
  obtain ⟨g,l,f,leaf,m,D,htr,hl,hm,hh,_⟩ := hc.history
  obtain ⟨hD,h₁,h₂⟩ := hh ht
  have hd := h.large
  have hp := hd.regular.pos
  have hw := hs.weight_pos hd
  have hy : C * Real.log d ≤ C * Real.log d * baseMass d T.J :=
    le_mul_of_one_le_right (mul_nonneg h.pos.le h.log.le) (le_max_left _ _)
  constructor
  · intro c
    linarith only [htr.branch (leaf c) (mem_univ _), h₁ c, hl, hm, hy, h.branch hs]
  have hb : (2:ℝ) / L2 d ^ 20 ≤ 2 / Real.log d ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos h.log _)
      ((pow_le_pow_left₀ h.log.le hd.log 3).trans (pow_le_pow_right₀ hd.regular.one (by decide)))
  have ht' := mul_le_mul_of_nonneg_right hb hw.le
  have ha := mul_le_mul_of_nonneg_left (h.payment_bound hs) h.pos.le
  have htiny : C ≤ weight d T.J / Real.log d ^ 3 :=
    (le_mul_of_one_le_right h.pos.le hd.growth.log_degree.le).trans (hy.trans (h.tiny hs))
  have hz : 0 ≤ decay i / s * weight d T.J := by
    have := h.positive
    unfold decay
    positivity
  have ht0 := mul_le_mul_of_nonneg_right h.low (div_nonneg hw.le (pow_nonneg h.log.le 3))
  have hpos := mul_nonneg h.pos.le hz
  unfold rate
  simp only [div_eq_mul_inv] at ht' ha htiny hz ht0 hpos h₂ ⊢
  have hw' := h.tiny hs
  rw [div_eq_mul_inv] at hw'
  rw [div_eq_mul_inv] at hD
  linarith only [htr.total, hm, hD, h₂, ht', ha, htiny, ht0, hpos, hw',
    show 0 ≤ weight d T.J * (Real.log d ^ 3)⁻¹ from mul_nonneg hw.le (inv_nonneg.mpr (pow_nonneg h.log.le 3))]

end Costs

end LinearArboricity.Payment

/-! Large expanders. The number of groups and the accumulated
terminal errors are both negligible compared with the order. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {C s : ℝ} {T : Task V k} {i : ℕ}

lemma fourth_power_degree (hd : Pool.Large d) :
    2 * L4 d ^ 4 ≤ (d:ℝ) ^ ((1:ℝ)/4) := by
  have hp := hd.pos
  have he : (2 * L4 d ^ 4)^4 ≤ (d:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right
      (show 16 ≤ L4 d by linarith only [small_constant hd]) (pow_nonneg hp.le 16)
    linarith only [hh, power_four hd (by decide : 17 ≤ 5000)]
  have hh := Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 1/4)
  rwa [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2 * L4 d ^ 4),
    show ((4:ℕ) : ℝ) * (1/4) = 1 by norm_num, Real.rpow_one] at hh

lemma ratio_degree (hd : Pool.Large d) : 8 * L4 d ^ 4 ≤ (d:ℝ) := by
  have hh := mul_le_mul_of_nonneg_right (show 8 ≤ L4 d by linarith only [small_constant hd])
    (pow_nonneg hd.pos.le 4)
  linarith only [hh, power_four hd (by decide : 5 ≤ 5000)]

namespace Costs

variable (h : Costs d i k s C)
include h

lemma upper : C ≤ L4 d := h.high.trans (four_lower h.large)

lemma big_mass (hs : T.Shape d) :
    8 * (C * Real.log d * baseMass d T.J) * L4 d ^ 3 ≤ (verts T.J).card := by
  have hd := h.large
  have hw := hs.weight_pos hd
  have hp := hd.pos
  have hu := zero_lt_one.trans hd.regular.degree
  have hz : L2 d ^ 26 ≤ L4 d :=
    (pow_le_pow_right₀ hd.regular.one (by decide : 26 ≤ 5000)).trans hd.separate
  refine le_trans ?_ (hs.weight_upper hd)
  have he := (h.scale_mass hs).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz hw.le) hu.le)
  calc
    _ ≤ 8 * (L4 d * weight d T.J / d) * L4 d ^ 3 := by gcongr
    _ = 8 * L4 d ^ 4 * weight d T.J / d := by ring
    _ ≤ weight d T.J := by
      rw [div_le_iff₀ hu]
      exact (mul_le_mul_of_nonneg_right (ratio_degree hd) hw.le).trans_eq (mul_comm _ _)

lemma big_defect (hk : k ≤ d) (ht : ¬T.Small d) :
    8 * (C * k) * L4 d ^ 3 ≤ (verts T.J).card := by
  have hd := h.large
  have hp := hd.pos
  have hh : (d:ℝ)^3 ≤ (verts T.J).card :=
    by exact_mod_cast (show d^3 ≤ (verts T.J).card from (not_le.mp ht).le)
  calc
    _ ≤ 8 * (L4 d * d) * L4 d ^ 3 := by have := h.upper; gcongr
    _ = (8 * L4 d ^ 4) * d := by ring
    _ ≤ (d:ℝ)^2 := (mul_le_mul_of_nonneg_right (ratio_degree hd) (Nat.cast_nonneg _)).trans_eq
      (sq _).symm
    _ ≤ _ := (pow_le_pow_right₀ hd.regular.degree.le (by decide : 2 ≤ 3)).trans hh

lemma big_terminal (hk : k ≤ d) :
    2 * (C * k * (verts T.J).card * (d:ℝ) ^ (-(5:ℝ)/4)) * L4 d ^ 3 ≤
      (verts T.J).card := by
  have hd := h.large
  have hp := hd.pos
  have hu := zero_lt_one.trans hd.regular.degree
  have he := mul_le_mul_of_nonneg_right (fourth_power_degree hd) hu.le
  rw [← Real.rpow_add_one hu.ne', show (1:ℝ)/4 + 1 = 5/4 by norm_num] at he
  rw [neg_div, Real.rpow_neg hu.le]
  calc
    _ ≤ 2 * (L4 d * d * (verts T.J).card * ((d:ℝ)^(5/4:ℝ))⁻¹) * L4 d ^ 3 := by
      have := h.upper
      gcongr
    _ = (2 * L4 d ^ 4 * d) * (verts T.J).card / (d:ℝ)^(5/4:ℝ) := by ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

lemma big (hs : T.Shape d) (hk : k ≤ d) (hc : T.Charges d s C) (ht : ¬T.Small d) :
    ∑ c, (T.cost c : ℝ) ≤ (verts T.J).card / L4 d ^ 3 := by
  obtain ⟨g,l,f,leaf,m,D,htr,_,hm,_,hh⟩ := hc.history
  obtain ⟨hD,h₁⟩ := hh ht
  have he : ∑ c, (T.cost c : ℝ) ≤ 2 * (C * Real.log d * baseMass d T.J + C * k) +
      C * k * (verts T.J).card * (d:ℝ) ^ (-(5:ℝ)/4) := by
    linarith only [hm, htr.total, hD, h₁]
  have hp := h.large.pos
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hp.le 3),
    h.big_mass hs, h.big_defect hk ht, h.big_terminal (T := T) hk]

end Costs

end LinearArboricity.Payment
