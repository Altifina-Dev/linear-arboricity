import LinearArboricity.CutTransferLayerScale

/-! Claim on the directed layers, with the layer sizes and parameters of §11. -/

open Finset Real Equiv
open scoped Classical

namespace LinearArboricity.Cut.ArcHypotheses

variable {U I : Type*} [Fintype U] [Fintype I] [Nonempty U] {E : U → U → Prop}
    {ζ t : ℝ} (h : ArcHypotheses E ζ t)
include h

theorem lower_order : 2 * ζ^40 ≤ (Fintype.card U : ℝ) := by
  have hp := h.pos
  have ht := h.start.matrix.time
  have he : 1/ζ^4 ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) ((by linarith only [h.large] : 2 ≤ ζ).trans
      (le_self_pow₀ h.one (by decide)))
  have hb : 4 * ζ^40 ≤ t := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith only [h.large] : 4 ≤ ζ)
      (pow_nonneg hp.le _)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h.one (by decide : 40+1 ≤ 6000)).trans h.size
  obtain ⟨v⟩ := ‹Nonempty U›
  have hh := (h.indeg v).1.trans (Nat.cast_le.mpr (card_le_univ _))
  linarith only [hh, hb, mul_le_mul_of_nonneg_left he ht.le]

theorem layer_fraction {A : Finset U} (ha : ⌊(Fintype.card U : ℝ)/ζ^40⌋₊ ≤ A.card) :
    0 < A.card / (Fintype.card U : ℝ) ∧ A.card / (Fintype.card U : ℝ) ≤ 1 ∧
      1 / (A.card / (Fintype.card U : ℝ)) ≤ ζ^50 := by
  have hp := h.pos
  have hn : (0:ℝ) < Fintype.card U := by positivity
  have he : 2 ≤ (Fintype.card U : ℝ) / ζ^40 :=
    (le_div_iff₀ (by positivity)).mpr h.lower_order
  have hc : (Fintype.card U : ℝ)/ζ^40 < A.card + 1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr ha) le_rfl)
  have hh : (0:ℝ) < A.card := by linarith only [he, hc]
  refine ⟨div_pos hh hn, (div_le_one hn).mpr (Nat.cast_le.mpr (card_le_univ _)), ?_⟩
  have hb : 2*ζ^40 ≤ ζ^50 := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith only [h.large] : 2 ≤ ζ)
      (pow_nonneg hp.le _)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h.one (by decide)
  refine le_trans ?_ hb
  rw [div_le_iff₀ (div_pos hh hn), ← mul_div_assoc, le_div_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_right
    (by linarith only [he, hc] : (Fintype.card U : ℝ)/ζ^40 ≤ 2*A.card)
    (pow_nonneg hp.le 40), div_mul_cancel₀ (Fintype.card U : ℝ) (pow_pos hp 40).ne']

theorem choose_layers (S : I → Finset U) (hi : Fintype.card I ≤ Fintype.card U)
    (hs : ∀ i, ⌊(Fintype.card U : ℝ)/ζ^40⌋₊ ≤ (S i).card) :
    ∃ e : Perm U, let T := fun i ↦ (S i).image e
      let α := fun i ↦ (S i).card / (Fintype.card U : ℝ)
      (∀ i, GoodLayer E (ζ^50) t (1/ζ^4) (α i) (T i) ∧
        GoodLayer (fun v u ↦ E u v) (ζ^50) t (1/ζ^4) (α i) (T i)) ∧
      ∀ i j, α i = α j →
        Expands (arcs (fun u : T i ↦ fun v : T j ↦ E u v))
          (unitSide (T i)) (unitSide (T j)) (target ζ/64 * t * α i) ∧
        ∃ f : T i ≃ T j, ∀ u : T i, E u (f u) := by
  have hp := h.pos
  have ha (i : I) := h.layer_fraction (hs i)
  have hc : 4 * (Fintype.card I : ℝ) < exp (ζ^50) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (by norm_num)).trans_lt h.few
  have hn : (0:ℝ) < Fintype.card U := by positivity
  exact h.start.choose_layers S (fun i ↦ (S i).card / (Fintype.card U : ℝ)) hc
    (fun i ↦ (ha i).1) (fun i ↦ (ha i).2.1) (fun i ↦ (ha i).2.2)
    (fun i ↦ layer_size h.large h.size (ha i).1 (ha i).2.2)
    (fun _ ↦ div_mul_cancel₀ _ hn.ne')
    (by linarith only [layer_small h.large, one_div_pos.mpr (pow_pos hp 4),
      show 0 < 20/ζ^12 by positivity])

end LinearArboricity.Cut.ArcHypotheses
