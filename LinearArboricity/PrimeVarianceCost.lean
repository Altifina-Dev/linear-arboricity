import LinearArboricity.CountFamily
import LinearArboricity.CountProtect

/-! Side and opening errors measured relative to the weight. The
absolute error at the opening also bounds its contribution to the
squared error after summing over a small family. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Scale Payment Body Waiting

universe u

variable {V J I : Type u} [Fintype V] [Fintype J] [Fintype I] {d K r : ℕ}
    {D : J → Task V K} {q t k : ℝ} {M : J → V → ℕ} {A : J → I → V → ℕ}

noncomputable def fee (d : ℕ) := L2 d ^ 26 / L4 d

lemma fee_nonneg (h : Pool.Large d) : 0 ≤ fee d :=
  div_nonneg (pow_nonneg h.regular.pos.le _) h.pos.le

lemma fee_bound (h : Pool.Large d) : 4 * fee d ≤ (1 / L2 d) ^ 2 := by
  have hp := h.regular.pos
  have hl := h.pos
  have hh : 4 * L2 d ^ 28 ≤ L4 d := by
    refine le_trans (mul_le_mul_of_nonneg_right (show 4 ≤ L2 d by linarith only
      [h.regular.scale]) (pow_nonneg hp.le 28)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h.regular.one (by decide : 28+1 ≤ 5000)).trans h.separate
  unfold fee
  field_simp
  linarith only [hh]

lemma fee_root (h : Pool.Large d) : 3 * fee d ≤ L4 d ^ (-(1:ℝ)/2) := by
  have hp := h.regular.pos
  have hl := h.pos
  have hh : 9 * L2 d ^ 52 ≤ L4 d := by
    refine le_trans (mul_le_mul_of_nonneg_right (show 9 ≤ L2 d by linarith only
      [h.regular.scale]) (pow_nonneg hp.le 52)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h.regular.one (by decide : 52+1 ≤ 5000)).trans h.separate
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast hl.le,show -(1:ℝ)/2*(2:ℕ) = -1 by norm_num,
    Real.rpow_neg_one]
  unfold fee
  field_simp
  linarith only [hh]

theorem opening_error (h : Subjects D d q t) (s : Source D M d) (j : J) (v : V) :
    |startDensity K M j v - share d (D j).J v| ≤ L2 d ^ 14 / L4 d := by
  have hp := h.large.pos
  have hh : 4 ≤ L2 d ^ 14 :=
    (show 4 ≤ L2 d by linarith only [h.large.regular.scale]).trans
      (le_self_pow₀ h.large.regular.one (by decide))
  have hl := (le_self_pow₀ h.large.one (by decide : 10 ≠ 0)).trans (Stage.minimum_bound d)
  exact (first_error h j (s.balanced j) v).trans
    ((div_le_div_of_nonneg_left (by norm_num) hp hl).trans
      (div_le_div_of_nonneg_right hh hp.le))

theorem opening_sum (h : Subjects D d q t) (s : Source D M d) (j : J) :
    ∑ v, |startDensity K M j v - share d (D j).J v| ≤ fee d * weight d (D j).J := by
  have hp := h.large.regular.pos
  have hz (v : V) (_ : v ∈ univ) (hv : v ∉ verts (D j).J) :
      |startDensity K M j v - share d (D j).J v| = 0 := by
    have hu := (s.size j v).trans (degree_out hv).le
    simp [startDensity,share,degree_out hv,Nat.eq_zero_of_le_zero hu]
  rw [← sum_subset (subset_univ _) hz]
  refine (sum_le_sum (fun v _ => opening_error h s j v)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((h.sites j).expander.weight_le h.large.regular)
    (fee_nonneg h.large))
  unfold fee
  apply le_of_eq
  field_simp

theorem Book.part_error (h : Book D M d q t A k r) (hh : Subjects D d q t)
    (hr : (r:ℝ) ≤ L2 d ^ 2) (j : J) (i : I) (Y : Finset V)
    (hy : Y = (D j).A ∨ Y = (D j).B) :
    |∑ v ∈ Y, (density A k j i v - startDensity K M j v)| ≤ fee d * weight d (D j).J := by
  have ha := (h.scalar j i Y _ (Or.inl ⟨hy,rfl⟩) _ (Or.inl rfl)).error (startDensity K M j)
  simp only [sub_self,mul_zero,sum_const_zero,abs_zero,zero_add] at ha
  have hp := hh.large.regular.pos
  have hl := hh.large.pos
  rw [← line_sum]
  refine ha.trans ((mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hh.sites j).expander.weight_le hh.large.regular)
    (fee_nonneg hh.large))
  unfold fee
  apply le_of_eq
  field_simp

end LinearArboricity.Fragments
