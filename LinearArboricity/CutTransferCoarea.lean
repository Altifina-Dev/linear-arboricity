import LinearArboricity.CutTransferMedian

/-! Discrete coarea by successively subtracting the least positive value. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {Z K : Type*} [Fintype Z] [Fintype K] {x y : K → Z} {w : K → ℝ}
    {γ : ℝ} {f : Z → ℝ}

noncomputable def flag (T : Finset Z) (z : Z) : ℝ := if z ∈ T then 1 else 0

noncomputable def variation (x y : K → Z) (w : K → ℝ) (f : Z → ℝ) :=
  ∑ e, w e * |f (x e) - f (y e)|

def SmallCuts (x y : K → Z) (w : K → ℝ) (γ : ℝ) :=
  ∀ T : Finset Z, T.card ≤ Tᶜ.card → γ * T.card ≤ variation x y w (flag T)

noncomputable def peel (f : Z → ℝ) (a : ℝ) (z : Z) := f z - a * flag (supportOf f) z

theorem peel_sum (f : Z → ℝ) (a : ℝ) :
    (∑ z, peel f a z) + a * (supportOf f).card = ∑ z, f z := by
  have he : ∑ z, flag (supportOf f) z = ((supportOf f).card : ℝ) := by
    unfold flag
    rw [← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul, mul_one]
  rw [← he]
  simp only [peel, sum_sub_distrib, ← mul_sum, sub_add_cancel]

theorem peel_abs {a : ℝ} (hf : ∀ z, 0 ≤ f z) (hp : ∀ z, 0 ≤ peel f a z) (u v : Z) :
    |f u - f v| = |peel f a u - peel f a v| +
      a * |flag (supportOf f) u - flag (supportOf f) v| := by
  by_cases hu : u ∈ supportOf f <;> by_cases hv : v ∈ supportOf f
  · rw [peel, peel, flag, flag, if_pos hu, if_pos hv]
    simp
  · have hh : f v = 0 := le_antisymm (not_lt.mp (mt mem_supportOf.mpr hv)) (hf v)
    have hl := hp u
    simp [peel, flag, hu, hv, hh, abs_of_nonneg (hf u)] at hl ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    ring
  · have hh : f u = 0 := le_antisymm (not_lt.mp (mt mem_supportOf.mpr hu)) (hf u)
    have hl := hp v
    simp [peel, flag, hu, hv, hh, abs_of_nonneg (hf v)] at hl ⊢
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  · simp [peel, flag, hu, hv]

theorem variation_peel (x y : K → Z) (w : K → ℝ) {a : ℝ} (hf : ∀ z, 0 ≤ f z)
    (hp : ∀ z, 0 ≤ peel f a z) :
    variation x y w f = variation x y w (peel f a) +
      a * variation x y w (flag (supportOf f)) := by
  rw [variation, variation, variation, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ ↦ by rw [peel_abs hf hp]; ring

theorem SmallCuts.coarea (h : SmallCuts x y w γ) {f : Z → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hs : (supportOf f).card ≤ (supportOf f)ᶜ.card) : γ * (∑ z, f z) ≤ variation x y w f := by
  by_cases hn : (supportOf f).Nonempty
  · obtain ⟨z, hz, hl⟩ := exists_min_image (supportOf f) f hn
    have hp (u) : 0 ≤ peel f (f z) u := by
      unfold peel flag
      split
      · rename_i hu
        simpa using sub_nonneg.mpr (hl u hu)
      · simpa using hf u
    have hsub : supportOf (peel f (f z)) ⊆ supportOf f := by
      intro u hu
      by_contra hn
      have hh := mem_supportOf.mp hu
      simp only [peel, flag, if_neg hn, mul_zero, sub_zero] at hh
      exact hn (mem_supportOf.mpr hh)
    have hlt : (supportOf (peel f (f z))).card < (supportOf f).card := by
      refine card_lt_card ⟨hsub, fun hh ↦ ?_⟩
      have hr := mem_supportOf.mp (hh hz)
      simp [peel, flag, hz] at hr
    have hs' := (card_le_card hsub).trans (hs.trans (card_le_card (compl_subset_compl.mpr hsub)))
    have hh := h.coarea hp hs'
    rw [variation_peel x y w hf hp, ← peel_sum f (f z)]
    linarith only [hh, mul_le_mul_of_nonneg_left (h _ hs) (mem_supportOf.mp hz).le]
  · have he (u) : f u = 0 :=
      le_antisymm (not_lt.mp (fun hu ↦ hn ⟨u, mem_supportOf.mpr hu⟩)) (hf u)
    simp [variation, he]
termination_by (supportOf f).card

end LinearArboricity.Cut
