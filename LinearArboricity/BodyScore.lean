import LinearArboricity.BodyCut

/-! Maximizing the average degree minus a multiple of the logarithm of
the order gives the degree and edge expansion required in §8.2. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Body
universe u

variable {V : Type u} [Fintype V] {D : SimpleGraph V} {W U X Y : Finset V} {a : ℝ}

noncomputable def avg (D : SimpleGraph V) (U : Finset V) : ℝ := inc D U / (U.card : ℝ)

noncomputable def score (D : SimpleGraph V) (a : ℝ) (U : Finset V) : ℝ :=
  avg D U - a * log U.card

structure Best (D : SimpleGraph V) (a : ℝ) (W U : Finset V) : Prop where
  pos : 0 ≤ a
  ne : U.Nonempty
  sub : U ⊆ W
  best : ∀ X ⊆ W, X.Nonempty → score D a X ≤ score D a U

lemma exists_best (D : SimpleGraph V) (ha : 0 ≤ a) (hw : W.Nonempty) :
    ∃ U, Best D a W U := by
  let L := W.powerset.filter Finset.Nonempty
  have hh : W ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hw⟩
  obtain ⟨U, hu, hb⟩ := exists_max_image L (score D a) ⟨_, hh⟩
  obtain ⟨hs, hn⟩ := mem_filter.mp hu
  exact ⟨U, ha, hn, mem_powerset.mp hs,
    fun X hx h => hb X (mem_filter.mpr ⟨mem_powerset.mpr hx, h⟩)⟩

lemma Best.eq (b : Best D a W U) :
    avg D U * (U.card : ℝ) = inc D U := by
  exact div_mul_cancel₀ _ (by exact_mod_cast (card_pos.mpr b.ne).ne')

lemma Best.lower (b : Best D a W U) : score D a W ≤ avg D U := by
  have h : (1 : ℝ) ≤ U.card := by exact_mod_cast (card_pos.mpr b.ne)
  exact (b.best _ (Subset.refl _) (b.ne.mono b.sub)).trans
    (sub_le_self _ (mul_nonneg b.pos (Real.log_nonneg h)))

lemma Best.loss (b : Best D a W U) (hx : X ⊆ U) :
    (inc D X : ℝ) + a * (log U.card - log X.card) * X.card ≤ avg D U * X.card := by
  by_cases hn : X.Nonempty
  · have hh := b.best X (hx.trans b.sub) hn
    have hc : (0 : ℝ) < X.card := by exact_mod_cast card_pos.mpr hn
    have ht : avg D X * (X.card : ℝ) = inc D X := div_mul_cancel₀ _ hc.ne'
    unfold score at hh
    linarith only [mul_le_mul_of_nonneg_right hh hc.le, ht]
  · simp [not_nonempty_iff_eq_empty.mp hn, inc, between]

lemma Best.bound (b : Best D a W U) (hx : X ⊆ U) :
    (inc D X : ℝ) ≤ avg D U * X.card := by
  by_cases hn : X.Nonempty
  · have hlog := Real.log_le_log (show (0 : ℝ) < X.card by exact_mod_cast card_pos.mpr hn)
      (show (X.card : ℝ) ≤ U.card by exact_mod_cast card_le_card hx)
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg b.pos (sub_nonneg.mpr hlog))
      (Nat.cast_nonneg _))).trans (b.loss hx)
  · simp [not_nonempty_iff_eq_empty.mp hn, inc, between]

lemma Best.degree (b : Best D a W U) {v : V} (hv : v ∈ U) :
    avg D U ≤ 2 * degIn D U v := by
  have he := inc_insert D (notMem_erase v U)
  rw [insert_erase hv] at he
  have ht : (inc D U : ℝ) = inc D (U.erase v) + 2 * (degIn D (U.erase v) v : ℝ) := by
    exact_mod_cast he
  have hc : ((U.erase v).card : ℝ) + 1 = U.card := by exact_mod_cast card_erase_add_one hv
  have hh : (degIn D (U.erase v) v : ℝ) ≤ degIn D U v := by
    exact_mod_cast degIn_mono D (erase_subset v U) v
  linarith only [b.eq, ht, hh, b.bound (erase_subset v U),
    congrArg (fun t : ℝ => avg D U * t) hc]

lemma Best.expand (b : Best D a W U) (hd : Disjoint X Y) (hu : X ∪ Y = U)
    (hx : X.card ≤ Y.card) :
    a * X.card ≤ 4 * (between D X Y : ℝ) := by
  by_cases hn : X.Nonempty
  · have hX : X ⊆ U := hu ▸ subset_union_left
    have hY : Y ⊆ U := hu ▸ subset_union_right
    have hc : (U.card : ℝ) = X.card + (Y.card : ℝ) := by
      rw [← hu, card_union_of_disjoint hd, Nat.cast_add]
    have hxx : (X.card : ℝ) ≤ Y.card := by exact_mod_cast hx
    have hp : (0 : ℝ) < X.card := by exact_mod_cast card_pos.mpr hn
    have hl := Real.log_le_log (show 0 < 2 * (X.card : ℝ) by positivity)
      (show 2 * (X.card : ℝ) ≤ U.card by linarith)
    rw [Real.log_mul (by norm_num) hp.ne'] at hl
    have ht : 1 / 2 ≤ log U.card - log X.card := by
      linarith only [hl, Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hi : (inc D U : ℝ) = inc D X + (inc D Y : ℝ) + 2 * (between D X Y : ℝ) := by
      rw [← hu]
      exact_mod_cast inc_union D hd
    linarith only [hi, b.loss hX, b.bound hY, b.eq,
      congrArg (fun t : ℝ => avg D U * t) hc,
      mul_le_mul_of_nonneg_left ht (mul_nonneg b.pos hp.le)]
  · simp [not_nonempty_iff_eq_empty.mp hn, between]

end LinearArboricity.Body
