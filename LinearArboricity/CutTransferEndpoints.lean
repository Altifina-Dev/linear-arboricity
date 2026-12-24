import LinearArboricity.CutTransferLayerClaim
import LinearArboricity.CutTransferMixScale

/-! Initial mass of the paths from their distinct prescribed endpoints. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] {E : U → U → Prop} {S : Finset U}
    {ζ t : ℝ} {D : Finset (Finset U)} {n : ℕ}

def FewStarts (E : U → U → Prop) (S : Finset U) (t ζ : ℝ) :=
  ∀ v, ((S.filter fun u ↦ E u v).card : ℝ) ≤ 5/ζ^24 * t

omit [Fintype U] in
theorem FewStarts.bound {x : I → U} (h : FewStarts E S t ζ) (hi : Function.Injective x)
    (hx : ∀ i, x i ∈ S) (hz : 0 < ζ) {α : ℝ} (ha : 1/(2*ζ^15) ≤ α)
    (ht : 0 < t) (v : U) : ∑ i, normArcs E (α*t) (x i) v ≤ 10/ζ^9 := by
  have hp := (by positivity : 0 < 1/(2*ζ^15)).trans_le ha
  have hs : (univ.image x).filter (fun u ↦ E u v) ⊆ S.filter (fun u ↦ E u v) := by
    refine filter_subset_filter _ ?_
    intro z h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact hx i
  have he : ∑ i, normArcs E (α*t) (x i) v = ∑ u ∈ univ.image x, normArcs E (α*t) u v := by
    rw [sum_image hi.injOn]
  rw [he, norm_sum, div_le_iff₀ (by positivity)]
  refine ((Nat.cast_le.mpr (card_le_card hs)).trans (h v)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ht.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 10/ζ^9))
  exact le_of_eq (by field_simp; ring)

theorem Mixing.collision (h : Mixing ζ) : (⌈ζ^3⌉₊ : ℝ) * (8*(10/ζ^9)) ≤ 1/16 := by
  have hp := h.pos
  have hh : (⌈ζ^3⌉₊ : ℝ) ≤ 2*ζ^3 := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    linarith only [one_le_pow₀ (by linarith only [h.base] : 1 ≤ ζ) (n := 3)]
  refine le_trans (mul_le_mul_of_nonneg_right hh (by positivity)) ?_
  field_simp
  linarith only [le_self_pow₀ (by linarith only [h.base] : 1 ≤ ζ) (by decide : 6 ≠ 0), h.large]

theorem ArcHypotheses.width [Nonempty U] (h : ArcHypotheses E ζ t)
    (hn : ⌊(Fintype.card U : ℝ) / ζ^15⌋₊ ≤ n) :
    0 < n ∧ (Fintype.card U : ℝ)/ζ^50 ≤ n ∧
      1/(2*ζ^15) ≤ n / (Fintype.card U : ℝ) := by
  have hp := h.pos
  have hu : (0:ℝ) < Fintype.card U := by positivity
  have hh : 2 * ζ^15 ≤ (Fintype.card U : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 15 ≤ 40))
      (by norm_num : (0:ℝ) ≤ 2)).trans h.lower_order
  have hc : (Fintype.card U : ℝ)/ζ^15 < n + 1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr hn) le_rfl)
  have hn' : 0 < n := Nat.cast_pos.mp (by
    linarith only [hc, (le_div_iff₀ (pow_pos hp 15)).mpr hh] : (0:ℝ) < n)
  have hu' : (Fintype.card U : ℝ) ≤ n * (2*ζ^15) := by
    linarith only [(div_lt_iff₀ (pow_pos hp 15)).mp hc, hh]
  refine ⟨hn', ?_, (div_le_div_iff₀ (by positivity) hu).mpr (by rwa [one_mul])⟩
  rw [div_le_iff₀ (by positivity)]
  refine hu'.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith only [h.large] : 2 ≤ ζ)
    (pow_nonneg hp.le _)) ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h.one (by decide)

end LinearArboricity.Cut
