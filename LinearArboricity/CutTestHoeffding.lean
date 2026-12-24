import LinearArboricity.ChoiceProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sharp exponential moment bound for one finite input

The derivative of the tilted mean is a variance. Bounding that variance
by a quarter of the square of the range yields the factor 1/8.
-/

open scoped Classical
open Finset Real

namespace LinearArboricity.Sampling

open LocalLemma

variable {Ω : Type*} [Fintype Ω] {w f : Ω → ℝ} {c : ℝ}

private theorem finite_variance (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : 0 < ∑ x, w x) (hc : ∀ x y, |f x - f y| ≤ c) :
    (∑ x, w x * (f x * f x)) * (∑ x, w x) - (∑ x, w x * f x)^2 ≤
      c^2 / 4 * (∑ x, w x)^2 := by
  have hn : (univ : Finset Ω).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hs
    exact lt_irrefl _ hs
  obtain ⟨u, _, hu⟩ := exists_min_image univ f hn
  obtain ⟨v, _, hv⟩ := exists_max_image univ f hn
  let a := (f u + f v) / 2
  have ha (x) : (f x - a)^2 ≤ c^2 / 4 := by
    have h : |f x - a| ≤ c / 2 := by
      unfold a
      rw [abs_le]
      constructor <;> linarith only [hu x (mem_univ _), hv x (mem_univ _), (abs_le.mp (hc v u)).2]
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h'
    linarith only [h']
  have hb (x) : w x * (f x * f x) - 2 * a * (w x * f x) + a^2 * w x ≤ c^2 / 4 * w x := by
    linarith only [mul_le_mul_of_nonneg_right (ha x) (hw x)]
  have he := sum_le_sum (s := univ) (fun x _ ↦ hb x)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at he
  linarith only [mul_le_mul_of_nonneg_right he hs.le,
    sq_nonneg ((∑ x, w x * f x) - a * ∑ x, w x)]

private noncomputable def M (w f : Ω → ℝ) (t : ℝ) := ∑ x, w x * exp (t * f x)
private noncomputable def N (w f : Ω → ℝ) (t : ℝ) := ∑ x, w x * exp (t * f x) * f x
private noncomputable def P (w f : Ω → ℝ) (t : ℝ) := ∑ x, w x * exp (t * f x) * (f x * f x)

private theorem M_positive (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) (f : Ω → ℝ) (t : ℝ) :
    0 < M w f t := by
  have hx : ∃ x, 0 < w x := by
    by_contra! h
    have he := sum_nonpos (s := univ) (fun x _ ↦ h x)
    linarith
  obtain ⟨x, hx⟩ := hx
  exact sum_pos' (fun y _ ↦ mul_nonneg (hw y) (exp_pos _).le)
    ⟨x, mem_univ _, mul_pos hx (exp_pos _)⟩

private theorem M_deriv (w f : Ω → ℝ) (t : ℝ) : HasDerivAt (M w f) (N w f t) t := by
  unfold M N
  refine HasDerivAt.fun_sum (fun x _ ↦ ?_)
  have he := (((hasDerivAt_id' t).mul_const (f x)).exp).const_mul (w x)
  simpa only [one_mul, mul_assoc] using he

private theorem N_deriv (w f : Ω → ℝ) (t : ℝ) : HasDerivAt (N w f) (P w f t) t := by
  unfold N P
  refine HasDerivAt.fun_sum (fun x _ ↦ ?_)
  have he := ((((hasDerivAt_id' t).mul_const (f x)).exp).const_mul (w x)).mul_const (f x)
  simpa only [one_mul, mul_assoc] using he

private theorem slope (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (hc : ∀ x y, |f x - f y| ≤ c) (t : ℝ) (ht : 0 ≤ t) :
    N w f t / M w f t - t * (c^2 / 4) ≤ mean w f := by
  let g (t : ℝ) := N w f t / M w f t - t * (c^2 / 4)
  have he (t : ℝ) : HasDerivAt g
      ((P w f t * M w f t - N w f t * N w f t) / (M w f t)^2 - 1 * (c^2 / 4)) t :=
    ((N_deriv _ _ t).div (M_deriv _ _ t) (M_positive hw hs _ _).ne').sub
      ((hasDerivAt_id' t).mul_const _)
  have ha : Antitone g := by
    refine antitone_of_deriv_nonpos (fun x ↦ (he x).differentiableAt) fun x ↦ ?_
    rw [(he x).deriv, sub_nonpos, one_mul, div_le_iff₀ (sq_pos_of_pos (M_positive hw hs _ _)), ← sq]
    exact finite_variance (fun y ↦ w y * exp (x * f y)) f
      (fun y ↦ mul_nonneg (hw y) (exp_pos _).le) (M_positive hw hs _ _) hc
  have hz : g 0 = mean w f := by simp [g, M, N, hs, mean]
  exact (ha ht).trans_eq hz

theorem finite_hoeffding (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (hc : ∀ x y, |f x - f y| ≤ c) :
    mean w (fun x ↦ exp (f x)) ≤ exp (mean w f + c^2 / 8) := by
  let g (t : ℝ) := M w f t * exp (-(t * mean w f + t^2 * (c^2 / 8)))
  have he (t : ℝ) : HasDerivAt g
      (N w f t * exp (-(t * mean w f + t^2 * (c^2 / 8))) + M w f t *
       (exp (-(t * mean w f + t^2 * (c^2 / 8))) *
        (-(1 * mean w f + (2 * t * 1) * (c^2 / 8))))) t := by
    have hd := (hasDerivAt_id' t).pow 2
    have hu := (M_deriv w f t).mul
      (((((hasDerivAt_id' t).mul_const (mean w f)).add (hd.mul_const (c^2/8))).neg).exp)
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hu
  have hd : Differentiable ℝ g := fun t ↦ (he t).differentiableAt
  have ha : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn
      hd.differentiableOn (fun t ht ↦ ?_)
    have hl := slope hw hs hc t (interior_subset ht)
    rw [sub_le_iff_le_add, div_le_iff₀ (M_positive hw hs f t)] at hl
    rw [(he t).deriv]
    linarith only [mul_le_mul_of_nonneg_right hl (exp_pos (-(t * mean w f + t^2 * (c^2 / 8)))).le]
  have hu := ha (Set.left_mem_Ici) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  have hz : g 0 = 1 := by simp [g, M, hs]
  rw [hz] at hu
  simp only [g, M, one_mul, one_pow, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at hu
  exact hu

end LinearArboricity.Sampling
