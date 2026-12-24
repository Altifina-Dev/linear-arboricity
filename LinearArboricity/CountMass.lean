import LinearArboricity.CountBook

/-! The two side tests give a bound for the mass at every group,
which is the hypothesis needed to choose the next split. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Scale Payment

universe u

variable {V J I W : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype W]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {x : W → Bool} {N k q t : ℝ} {d K n : ℕ} {D : J → Task V K} {X : Finset V}
    {A : J → I → V → ℕ} {B : J → I × Bool → V → ℕ}

open Body Waiting

variable {M : J → V → ℕ} {r : ℕ}

theorem sides_sum (D : Task V K) (f : V → ℝ)
    (hu : D.A ∪ D.B = verts D.J) (ha : Disjoint D.A D.B)
    (hz : ∀ v, v ∉ verts D.J → f v = 0) :
    (∑ v, f v) = (∑ v ∈ D.A, f v) + ∑ v ∈ D.B, f v := by
  rw [← sum_union ha,hu]
  exact (sum_subset (subset_univ _) (fun v _ hv => hz v hv)).symm

theorem side_cost (h : Pool.Large d) (hr : (r:ℝ) ≤ L2 d ^ 2)
    {w z : ℝ} (hz : 0 ≤ z) (hw : z / L2 d ^ 12 ≤ w) :
    r * (L2 d^12 / L4 d * z) ≤ w/4 := by
  have hp := h.regular.pos
  have hl := h.pos
  refine le_trans ?_ (div_le_div_of_nonneg_right hw (by norm_num))
  apply (mul_le_mul_of_nonneg_right hr (by positivity)).trans
  have hh : 4 * L2 d ^ 26 ≤ L4 d := by
    refine le_trans (mul_le_mul_of_nonneg_right (show 4 ≤ L2 d by linarith only
      [h.regular.scale]) (pow_nonneg hp.le 26)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h.regular.one (by decide : 26+1 ≤ 5000)).trans h.separate
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh hz]

theorem line_sum (Y : Finset V) (f : V → ℝ) :
    ∑ v, TagTest.restrict Y (fun _ => 1) v * f v = ∑ v ∈ Y, f v := by
  conv_rhs => rw [show Y = univ.filter (· ∈ Y) by ext; simp, sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ Y <;> simp [TagTest.restrict,hv]

theorem Book.part (h : Book D M d q t A k r) (hh : Subjects D d q t)
    (hr : (r:ℝ) ≤ L2 d ^ 2) (j : J) (i : I) (Y : Finset V)
    (hy : Y = (D j).A ∨ Y = (D j).B) :
    ∑ v ∈ Y, (density A k j i v - startDensity K M j v) ≤ weight d (D j).J / 4 := by
  have ha := (h.scalar j i Y _ (Or.inl ⟨hy,rfl⟩) _ (Or.inl rfl)).error (startDensity K M j)
  simp only [sub_self,mul_zero,sum_const_zero,abs_zero,zero_add] at ha
  have hl := side_cost hh.large hr (Nat.cast_nonneg _) ((hh.sites j).expander.weight_le hh.large.regular)
  rw [← line_sum]
  exact (le_abs_self _).trans (ha.trans hl)

end LinearArboricity.Fragments
