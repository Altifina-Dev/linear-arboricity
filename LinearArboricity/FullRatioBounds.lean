import LinearArboricity.BodyExtract

/-! The quotient in the extraction step of §8.2, with no change of
objective. The incidence convention divides by two to count edges. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Body.Ratio
open Scale

universe u

variable {V : Type u} [Fintype V] {D : SimpleGraph V} {W U X : Finset V} {d : ℕ}

noncomputable def quotient (D : SimpleGraph V) (d : ℕ) (X : Finset V) :=
  ((inc D X : ℝ) / 2) / ((X.card : ℝ) ^ (1 + 1/log (n0 d)))

structure Maximizes (D : SimpleGraph V) (d : ℕ) (W U : Finset V) : Prop where
  ne : U.Nonempty
  sub : U ⊆ W
  best : ∀ X ⊆ W, X.Nonempty → quotient D d X ≤ quotient D d U

lemma choose (D : SimpleGraph V) (d : ℕ) (hw : W.Nonempty) :
    ∃ U, Maximizes D d W U := by
  let L := W.powerset.filter Finset.Nonempty
  have hh : W ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hw⟩
  obtain ⟨U,hu,hb⟩ := exists_max_image L (quotient D d) ⟨_,hh⟩
  obtain ⟨hs,hn⟩ := mem_filter.mp hu
  exact ⟨U,hn,mem_powerset.mp hs,
    fun X hx h => hb X (mem_filter.mpr ⟨mem_powerset.mpr hx,h⟩)⟩

lemma log_size (h : Ready d) : 1 ≤ log (n0 d) := by
  have ht : (0:ℝ) < n0 d := lt_of_lt_of_le (exp_pos _) (Nat.le_ceil _)
  exact (Real.le_log_iff_exp_le ht).mpr
    ((Real.exp_le_exp.mpr (one_le_pow₀ h.one)).trans (Nat.le_ceil _))

lemma quotient_eq (D : SimpleGraph V) (d : ℕ) (h : X.Nonempty) :
    quotient D d X = (avg D X / 2) / exp (log X.card / log (n0 d)) := by
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (card_pos.mpr h)
  rw [quotient,Real.rpow_add hp,Real.rpow_one,Real.rpow_def_of_pos hp,← div_eq_mul_one_div,avg]
  ring

lemma Maximizes.comparison (b : Maximizes D d W U) (hx : X ⊆ W) (hn : X.Nonempty) :
    avg D X ≤ avg D U * exp ((log X.card - log U.card) / log (n0 d)) := by
  have hh := b.best X hx hn
  rw [quotient_eq _ _ hn,quotient_eq _ _ b.ne,
    div_le_div_iff₀ (exp_pos _) (exp_pos _)] at hh
  rw [sub_div,exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  linarith only [hh]

lemma Maximizes.density (b : Maximizes D d W U) (h : Ready d)
    (hc : W.card ≤ n0 d) (ha : cutoff d / 2 ≤ avg D W) :
    cutoff d / (2 * exp 1) ≤ avg D U := by
  have hv := b.ne.mono b.sub
  have hu : 0 ≤ log U.card := Real.log_nonneg (by exact_mod_cast card_pos.mpr b.ne)
  have hw := Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr hv)) (Nat.cast_le.mpr hc)
  have ht := zero_lt_one.trans_le (log_size h)
  have he := Real.exp_le_exp.mpr
    (show (log W.card - log U.card) / log (n0 d) ≤ 1 from (div_le_one ht).mpr (by linarith))
  have hg : 0 ≤ avg D U := by unfold avg; positivity
  rw [← div_div,div_le_iff₀ (exp_pos _)]
  exact ha.trans ((b.comparison (Subset.refl _) hv).trans (mul_le_mul_of_nonneg_left he hg))

lemma density_floor (h : Ready d) : 2*floorDeg d ≤ cutoff d / (2 * exp 1) := by
  have hp := h.pos
  have he : exp 1 ≤ 4 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    rw [show (4:ℝ) = 2*2 by norm_num,← Real.le_log_iff_exp_le (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    norm_num at hh
    linarith
  unfold floorDeg cutoff
  rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity),pow_succ (L2 d) 11]
  have hw := mul_le_mul_of_nonneg_left
    (show 4*exp 1 ≤ L2 d by linarith only [h.scale,he])
    (mul_nonneg h.dpos.le (pow_nonneg hp.le 11))
  linarith only [hw]

lemma floor_covers (h : Ready d) : 4*rate d*log (n0 d) ≤ floorDeg d := by
  have hp := h.pos
  refine le_trans (mul_le_mul_of_nonneg_left h.size
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.rate_pos.le)) ?_
  have hw : 4 * L2 d ^ 2001 * L2 d ^ 12 ≤ L2 d ^ 2100 := by
    rw [mul_assoc,← pow_add]
    refine le_trans (mul_le_mul_of_nonneg_right
      (show 4 ≤ L2 d by linarith only [h.scale]) (pow_nonneg h.pos.le _)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h.one (by decide)
  unfold rate floorDeg
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hw h.dpos.le]

lemma exp_saving {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) : exp (-z) ≤ 1 - z/2 := by
  rw [Real.exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (by linarith))
  nlinarith only [hz,hu]

lemma Maximizes.restrict (b : Maximizes D d W U) (h : Ready d)
    (hc : W.card ≤ n0 d) (ha : cutoff d / 2 ≤ avg D W) : Best D (4*rate d) U U := by
  refine ⟨mul_nonneg (by norm_num) h.rate_pos.le,b.ne,Subset.rfl,?_⟩
  intro X hx hn
  have hx' : (0:ℝ) < X.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hu : (0:ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr b.ne)
  have hl := zero_lt_one.trans_le (log_size h)
  have hv := sub_nonneg.mpr (Real.log_le_log hx' (Nat.cast_le.mpr (card_le_card hx)))
  let z := (log U.card - log X.card) / log (n0 d)
  have hz : 0 ≤ z := div_nonneg hv hl.le
  have hz' : z ≤ 1 := by
    exact (div_le_one hl).mpr ((sub_le_self _
      (Real.log_nonneg (by exact_mod_cast card_pos.mpr hn))).trans
      (Real.log_le_log hu (Nat.cast_le.mpr ((card_le_card b.sub).trans hc))))
  have ht := b.comparison (hx.trans b.sub) hn
  rw [show (log X.card - log U.card) / log (n0 d) = -z by unfold z; ring] at ht
  have hg : 0 ≤ avg D U := by unfold avg; positivity
  have hb := ht.trans (mul_le_mul_of_nonneg_left (exp_saving hz hz') hg)
  have hm := (density_floor h).trans (b.density h hc ha)
  have he : 4*rate d*z*log (n0 d) = 4*rate d*(log U.card - log X.card) := by
    rw [mul_assoc,show z * log (n0 d) = log U.card - log X.card from div_mul_cancel₀ _ hl.ne']
  unfold score
  linarith only [he,hb,mul_le_mul_of_nonneg_right (floor_covers h) hz,
    mul_le_mul_of_nonneg_right hm hz]

end LinearArboricity.Body.Ratio
