import LinearArboricity.RoundEnter

/-! The three prescribed rounds fit strictly above the
activation threshold. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

variable {m z : ℕ} {Z : Finset V}


namespace RoundBoard

theorem large_log (b : Setup V) : 100000 ≤ log b.w := by
  have hu := Real.rpow_le_self_of_one_le b.scales.one (by norm_num : (1:ℝ)/4 ≤ 1)
  linarith only [hu,b.scales.threshold,b.low]

theorem large_sep (b : Setup V) (i : b.Time) :
    20000 ≤ log (Payment.sep b.w i.val) := by
  have hp := zero_lt_one.trans b.scales.positive
  have hh := Real.log_le_log (Real.rpow_pos_of_pos hp _) (sep_bounds b.scales.positive i.val).2.le
  rw [Real.log_rpow hp,Real.log_mul (by norm_num)
    (by exact_mod_cast (Payment.dyadic b.w i.val).pos.ne')] at hh
  have ht : (1:ℝ)/4 ≤ exponent i.val := le_add_of_nonneg_right (by positivity)
  have hc := mul_le_mul_of_nonneg_right ht (Real.log_pos b.scales.positive).le
  linarith only [hc,hh,large_log b, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem eight (b : Setup V) (i : b.Time) :
    8*dyadicBelow (log b.w) ≤ Payment.sep b.w i.val := by
  have hp := zero_lt_one.trans b.scales.positive
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp ((1:ℝ)/8))
  rw [Real.log_rpow hp] at hl
  have hu : 128 ≤ b.w ^ ((1:ℝ)/8) := by linarith only [hl,large_log b]
  have he : b.w ^ ((1:ℝ)/8) * b.w ^ ((1:ℝ)/8) ≤ b.w ^ exponent i.val := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le b.scales.positive.le
      (by unfold exponent; linarith only [show 0 ≤ (1:ℝ)/(i.val+4) by positivity])
  have ha := mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hp.le ((1:ℝ)/8))
  have ht := (sep_bounds b.scales.positive i.val).2
  have hh : 8*(dyadicBelow (log b.w):ℝ) ≤ Payment.sep b.w i.val := by
    linarith only [hl,he,ha,ht,(dyadic_bounds b.scales.one).1]
  exact_mod_cast hh

theorem levels (b : Setup V) (i : b.Time) :
    ∃ l : ℕ, Payment.sep b.w i.val = 2*(2*(2*(2^l*dyadicBelow (log b.w)))) := by
  have hd : Stage.Dyadic (8*dyadicBelow (log b.w)) := by
    refine ⟨3 + Nat.log 2 ⌊log b.w⌋₊,?_⟩
    rw [pow_add]
    rfl
  obtain ⟨l,hl⟩ := power_ratio hd (Payment.dyadic _ _) (eight b i)
  exact ⟨l,by rw [← hl]; ring⟩

theorem even_cost (b : Setup V) : 2 ∣ dyadicBelow (log b.w) := by
  have hl := (dyadic_bounds b.scales.one).2
  have ht : (2:ℝ) ≤ dyadicBelow (log b.w) := by linarith only [hl,large_log b]
  obtain ⟨l,he⟩ := power_ratio (show Stage.Dyadic 2 from ⟨1,rfl⟩)
    (show Stage.Dyadic (dyadicBelow (log b.w)) from ⟨_,rfl⟩) (by exact_mod_cast ht)
  exact he ▸ dvd_mul_left _ _

end RoundBoard

end LinearArboricity.Channel
