import LinearArboricity.CutTransferReserves
import LinearArboricity.CutTransferMixScale

/-! The connection, switch and endpoint layers in the directed Hamilton cycle argument. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] [Nonempty U] {E : U → U → Prop}
    {ζ t : ℝ} {w : I → ℕ} {S : I → Finset U}

abbrev Outer := Fin 2 ⊕ Fin 2
abbrev Zone (ζ : ℝ) := Fin ⌈ζ^3⌉₊ ⊕ Outer

noncomputable def widthAt (n : ℕ) (ζ : ℝ) (i : ℕ) : ℕ := ⌊(n : ℝ) / ζ^i⌋₊

noncomputable def widths (n : ℕ) (ζ : ℝ) : Zone ζ → ℕ
  | .inl _ => widthAt n ζ 15
  | .inr (.inl _) => widthAt n ζ 24
  | .inr (.inr _) => widthAt n ζ 40

namespace Mixing

variable (h : Mixing ζ)
include h

theorem widths_anti (n : ℕ) : Antitone (widthAt n ζ) := by
  intro i j hij
  have hp := h.pos
  exact Nat.floor_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by linarith only [h.base]) hij))

theorem widths_outer (n : ℕ) :
    (∑ i : Outer, (widths n ζ (.inr i) : ℝ)) ≤ 4/ζ^24*n := by
  have hp := h.pos
  have ha : (widthAt n ζ 40 : ℝ) ≤ widthAt n ζ 24 :=
    Nat.cast_le.mpr (h.widths_anti n (by decide : 24 ≤ 40))
  have hb : (widthAt n ζ 24 : ℝ) ≤ n / ζ^24 := Nat.floor_le (by positivity)
  simp only [Outer, Fintype.sum_sum_type, widths, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [ha,hb]

theorem widths_total (n : ℕ) :
    (∑ i, (widths n ζ i : ℝ)) ≤ 2/ζ^12*n := by
  have hp := h.pos
  have ho : 1 ≤ ζ := by linarith only [h.base]
  have h₁ : (widthAt n ζ 15 : ℝ) ≤ n / ζ^15 := Nat.floor_le (by positivity)
  have h₂ : (n : ℝ)/ζ^24 ≤ n/ζ^15 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ ho (by decide))
  have h₃ : ζ^3 + 5 ≤ 2*ζ^3 := by
    linarith only [h.base, le_self_pow₀ ho (by decide : 3 ≠ 0)]
  rw [Fintype.sum_sum_type]
  refine le_trans (add_le_add (le_refl _) (h.widths_outer n)) ?_
  simp only [widths, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine le_trans (add_le_add (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le
    h₁ (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left h₂ (by norm_num))) ?_
  calc
    _ = (ζ^3 + 5)*(n/ζ^15) := by ring
    _ ≤ 2*ζ^3*(n/ζ^15) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by field_simp

theorem widths_fit (n : ℕ) : ∑ i, widths n ζ i ≤ n := by
  have hp := h.pos
  have hh : 2 / ζ^12 ≤ 1 := (div_le_one (by positivity)).mpr
    ((by linarith only [h.base] : 2 ≤ ζ).trans (le_self_pow₀ (by linarith only [h.base])
      (by decide)))
  have he := (h.widths_total n).trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hh)
  exact_mod_cast he

end Mixing

abbrev Zones (E : U → U → Prop) (ζ t : ℝ) (S : Zone ζ → Finset U) :=
  Reserves E ζ t (widths (Fintype.card U) ζ) S

theorem ArcHypotheses.zones (h : ArcHypotheses E ζ t) (hm : Mixing ζ) :
    ∃ S, Zones E ζ t S := by
  refine h.reserve (hm.widths_fit _) ?_
  rintro (i | (i | i))
  · exact hm.widths_anti _ (by decide : 15 ≤ 40)
  · exact hm.widths_anti _ (by decide : 24 ≤ 40)
  · exact le_rfl

end LinearArboricity.Cut
