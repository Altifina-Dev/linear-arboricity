import LinearArboricity.CutTransferLayer

/-! Separating the deterministic and random changes for the return layers. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U V Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    {W : U → V → ℝ} {R : Side V Y} {α β ε r t : ℝ} {m : ℕ} {A : Finset U}

noncomputable def bias (A : Finset U) (q : ℝ) (u : U) : ℝ := (if u ∈ A then q else 0) - 1

omit [Fintype V] in
theorem bias_bound (h : ∀ u v, 0 ≤ W u v) (hs : ∀ v, ∑ u, W u v ≤ 2)
    (he : 0 ≤ ε) {q : ℝ} (hl : 1 ≤ q) (hu : q ≤ 1 + ε)
    (hx : ∀ v, ∑ u ∈ Aᶜ, W u v ≤ ε) (v : V) :
    ∑ u, |bias A q u| * W u v ≤ 3 * ε := by
  have hh (u) : |bias A q u| * W u v ≤ ε * W u v + (if u ∈ Aᶜ then W u v else 0) := by
    by_cases ha : u ∈ A
    · rw [bias, if_pos ha, abs_of_nonneg (by linarith), if_neg (by simpa using ha)]
      simpa only [add_zero] using mul_le_mul_of_nonneg_right
        (by linarith only [hu] : q - 1 ≤ ε) (h u v)
    · rw [bias, if_neg ha, if_pos (mem_compl.mpr ha)]
      simpa using mul_nonneg he (h u v)
  refine le_trans (sum_le_sum (fun u _ ↦ hh u)) ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
  linarith only [mul_le_mul_of_nonneg_left (hs v) he, hx v]

omit [Fintype V] [Fintype Y] in
theorem decompose (A : Finset U) (T : Finset A) (ha : 0 < α) (hb : 0 < β)
    (W : U → V → ℝ) (R : Side V Y) (S : Finset Y) :
    response W R (fun u ↦ gain α (bits (T.image Subtype.val) u)) S =
      response (fun a : A ↦ W a) R (fun a ↦ β/α * gain β (bits T a)) S +
      response W R (bias A (β/α)) S := by
  rw [← sub_eq_iff_eq_add, response, response, ← sum_sub_distrib]
  let f (u : U) := gain α (bits (T.image Subtype.val) u) * phi (level W R S u) -
    bias A (β/α) u * phi (level W R S u)
  have he : ∑ u, f u = ∑ u ∈ A, f u := by
    symm
    refine sum_subset (subset_univ _) fun u _ hu ↦ ?_
    simp [f, bias, gain, bits, hu]
  change ∑ u, f u = _
  rw [he, ← sum_attach]
  refine sum_congr rfl fun u _ ↦ ?_
  have hmem : (u : U) ∈ T.image Subtype.val ↔ u ∈ T := by
    refine ⟨fun h ↦ ?_, mem_image_of_mem _⟩
    obtain ⟨a, ha, he⟩ := mem_image.mp h
    exact (Subtype.val_injective he) ▸ ha
  change f u.val = β/α * gain β (bits T u) * phi (level W R S u.val)
  unfold f bias gain bits
  by_cases hu : u ∈ T <;> simp only [decide_eq_true_eq, hmem, hu, u.property,
    if_true, if_false] <;> field_simp <;> ring

theorem excluded_change (w : Bounds W r t) (hs : ∀ v, ∑ u, W u v ≤ 2)
    (he : 0 ≤ ε) (ha : 0 < α) (hb : 0 < β) (hl : 1 ≤ β/α) (hu : β/α ≤ 1 + ε)
    (hr : 1/α ≤ r) (hq : β ≤ 1) (hx : ∀ v, ∑ u ∈ Aᶜ, W u v ≤ ε)
    (hm : total R univ ≤ m * √t) (T : Finset A)
    (ht : Tests (fun a : A ↦ W a) r t m (fun a ↦ β/α * gain β (bits T a))) :
    Change W (unitSide U) (layer (T.image Subtype.val) ha) R (2/r^5 + 6*ε) := by
  intro S
  simp only [layer_gain]
  rw [decompose A T ha hb]
  have hw := w.restrict (⟨Subtype.val, Subtype.val_injective⟩ : A ↪ U)
  have hc := deterministic w.nonneg R _ (bias_bound w.nonneg hs he hl hu hx) S
  have hh (a : A) : |β/α * gain β (bits T a)| ≤ r := by
    have hu' := div_le_div_of_nonneg_right hq ha.le
    have hp := div_pos hb ha
    unfold gain
    split
    · rw [mul_sub, mul_one, show β/α * (1/β) = 1/α by field_simp, abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
  have hd := hw.response hh ht R S ((total_subset R S).trans hm)
  rw [add_mul, show 6*ε = 2*(3*ε) by ring]
  exact (abs_add_le _ _).trans (add_le_add hd hc)

end LinearArboricity.Cut
