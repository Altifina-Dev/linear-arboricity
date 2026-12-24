import LinearArboricity.CutTransferArcs
import LinearArboricity.ChoiceConcentrate

/-! Degree tests for a uniform layer, obtained by conditioning independent bits. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

open Sampling LocalLemma

variable {U : Type*} [Fintype U] {r t α ε : ℝ} {n : ℕ} {S : Finset U}

noncomputable def deviation (S : Finset U) (α ε t : ℝ) (x : U → Bool) : ℝ :=
  if α * ε * t ≤ |((S.filter fun u ↦ x u).card : ℝ) - S.card * α| then 1 else 0

omit [Fintype U] in
theorem deviation_nonneg (S : Finset U) (α ε t : ℝ) (x : U → Bool) :
    0 ≤ deviation S α ε t x := by unfold deviation; split <;> norm_num

theorem deviation_mean (ha : 0 < α) (ha' : α ≤ 1) (he : 0 ≤ ε)
    (ht : 16*r ≤ α^2 * ε^2 * t) (hs : (S.card : ℝ) ≤ 2*t) :
    mean (weight (fun _ : U ↦ coin α)) (deviation S α ε t) ≤ 2 * exp (-(8*r)) := by
  let f (x : U → Bool) : ℝ := ((S.filter fun u ↦ x u).card : ℝ)
  let bad (x : U → Bool) := α * ε * t ≤ |f x - S.card * α|
  have hm : mean (weight (fun _ : U ↦ coin α)) f = S.card * α := by
    simpa [f] using count_bits (fun _ : U ↦ α) S
  have hr : Reads f S := by
    intro x y h
    have hh : S.filter (fun u ↦ x u) = S.filter (fun u ↦ y u) := by
      exact filter_congr (fun u hu ↦ by rw [h u hu])
    unfold f
    rw [hh]
  have hu : 8*r + (α*ε)^2/8*(∑ _u ∈ S, (1:ℝ)^2) ≤ (α*ε)*(α*ε*t) := by
    rw [sum_const, nsmul_eq_mul]
    linarith only [ht, mul_le_mul_of_nonneg_right hs (sq_nonneg (α*ε)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (sq_nonneg (α * ε))]
  exact hoeffding_tail (fun _ ↦ coin_pos ha.le ha') (fun _ ↦ coin_sum _) hr
    (count_changes S) (by positivity) hu bad (fun x hx ↦ by rw [hm]; exact hx)

theorem deviation_fixed (ha : 0 < α) (ha' : α ≤ 1) (he : 0 ≤ ε)
    (ht : 16*r ≤ α^2 * ε^2 * t) (hs : (S.card : ℝ) ≤ 2*t)
    (hr : 2 ≤ r) (hu : (Fintype.card U : ℝ) ≤ exp r)
    (hm : α * Fintype.card U = n) (hn : n ≤ Fintype.card U) :
    (∑ T ∈ powersetCard n univ, deviation S α ε t (bits T)) ≤
      (Fintype.card U).choose n * exp (-(4*r)) := by
  refine le_trans (condition_size ha.le ha' hm hn _ (deviation_nonneg S α ε t)
    (deviation_mean ha ha' he ht hs)) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h₁ : (Fintype.card U + 1:ℝ) ≤ exp (2*r) := by
    rw [two_mul, exp_add]
    nlinarith only [hr, hu, Real.add_one_le_exp r]
  have h₂ : 2 ≤ exp r := by linarith only [hr, Real.add_one_le_exp r]
  refine le_trans (mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
    (by positivity) (exp_pos _).le) ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [hr]

theorem degree_ok (ha : 0 < α) {T : Finset U} {p : U → Prop}
    (hd : t * (1-ε) ≤ ((univ.filter p).card : ℝ) ∧ ((univ.filter p).card : ℝ) ≤ t * (1+ε))
    (hf : deviation (univ.filter p) α ε t (bits T) < 1) :
    α*t * (1-2*ε) ≤ ((T.filter p).card : ℝ) ∧ ((T.filter p).card : ℝ) ≤ α*t * (1+2*ε) := by
  unfold deviation at hf
  split at hf
  · exact False.elim (lt_irrefl _ hf)
  rename_i h
  have he : (univ.filter p).filter (fun u ↦ bits T u) = T.filter p := by
    ext u
    simp [bits, and_comm]
  rw [he] at h
  obtain ⟨hl, hr⟩ := abs_lt.mp (not_le.mp h)
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_left hd.1 ha.le]
  · linarith only [hr, mul_le_mul_of_nonneg_left hd.2 ha.le]

end LinearArboricity.Cut
