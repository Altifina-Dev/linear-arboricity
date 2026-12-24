import LinearArboricity.ChoiceEvents
import LinearArboricity.ChoicePrecision

/-! Local dependence bounds for orientations and ranks. -/

open scoped Classical
open Finset SimpleGraph Real

namespace LinearArboricity.Cycles.Ranks

attribute [local instance 2500] rankDec

universe u

variable {V : Type u} [Fintype V] {n r : ℕ} {h μ : ℝ} {A T : Fin n → SimpleGraph V}

theorem read_bound (s : Size h μ r) (th : Thinned A T h μ)
    (M : SimpleGraph V) (i : Row V n r) : ((read M T i).card : ℝ) ≤ 4 * μ := by
  refine le_trans (Nat.cast_le.mpr card_image_le) ?_
  cases i with
  | inl j =>
    have he : ((tips (T j)).card : ℝ) ≤ 2 * (T j).edgeFinset.card := by
      exact_mod_cast tips_count (T j)
    change ((tips (T j)).card : ℝ) ≤ _
    linarith only [he, th.labels_high j, s.doubled]
  | inr p =>
    change ((around T p.1).card : ℝ) ≤ _
    exact (Nat.cast_le.mpr (around_bound T p.1)).trans
      ((th.ends p.1).trans (by linarith only [s.doubled, s.mass_pos]))

private theorem area_sum (T : Fin n → SimpleGraph V) (x : V) :
    (univ.filter fun i : Row V n r ↦ x ∈ area T i).card =
      (univ.filter fun j ↦ x ∈ tips (T j)).card + (around T x).card * (2 * r) := by
  simp only [card_eq_sum_ones, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, area]
  have he (y : V) : x ∈ around T y ↔ y ∈ around T x := around_symm
  simp only [he, sum_const, card_univ, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul, ← mul_sum, ← sum_filter]
  simp [mul_comm]
  ring

theorem area_column (s : Size h μ r) (th : Thinned A T h μ) (x : V) :
    ((univ.filter fun i : Row V n r ↦ x ∈ area T i).card : ℝ) ≤ 6 * exp h * exp h := by
  rw [area_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hu := (th.ends x).trans s.doubled
  have ha := (Nat.cast_le.mpr (tips_column T x)).trans hu
  have hb := (Nat.cast_le.mpr (around_bound T x)).trans hu
  have he : 1 ≤ exp h := Real.one_le_exp_iff.mpr s.pos.le
  have hl := mul_le_mul hb (mul_le_mul_of_nonneg_left s.rsmall (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity) (mul_nonneg (by norm_num) s.mass_pos.le)
  linarith only [hl, ha, mul_le_mul_of_nonneg_right s.upper (exp_pos h).le,
    mul_le_mul_of_nonneg_left he s.mass_pos.le]

theorem overlap (hh : 100 ≤ h) : 12 * exp h * exp h ≤ exp (10*h) := by
  have h₁ : 12 ≤ exp (8*h) := by linarith [Real.add_one_le_exp (8*h)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) (exp_pos _).le) ?_
  rw [← exp_add, ← exp_add, show 8*h + h + h = 10*h by ring]

theorem read_column (s : Size h μ r) (th : Thinned A T h μ)
    (M : SimpleGraph V) (k : Sym2 V) :
    ((univ.filter fun i : Row V n r ↦ k ∈ read M T i).card : ℝ) ≤ exp (10*h) := by
  let X := univ.filter fun x ↦ key M x = k
  let B x := univ.filter fun i : Row V n r ↦ x ∈ area T i
  have hx : (X.card : ℝ) ≤ 2 := by exact_mod_cast key_card M k
  have hc : (univ.filter fun i : Row V n r ↦ k ∈ read M T i) ⊆ X.biUnion B := by
    intro i hi
    obtain ⟨x, h, hk⟩ := mem_image.mp (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hk⟩, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  calc
    _ ≤ ((∑ x ∈ X, (B x).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hc).trans card_biUnion_le)
    _ ≤ ∑ _x ∈ X, 6 * exp h * exp h := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun x _ ↦ area_column s th x
    _ ≤ 12 * exp h * exp h := by
      rw [sum_const, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (exp h))]
    _ ≤ _ := overlap s.large

end LinearArboricity.Cycles.Ranks
