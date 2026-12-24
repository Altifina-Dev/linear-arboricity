import LinearArboricity.CutTransferExitScore
import LinearArboricity.CutTransferExitLinked

/-!
Numerical margin at the last split, before charging cancellations.
For the starting-vertex bound one needs only the earlier sample
score, the retention award and the last sign test.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Outlet
open Payment Cycles.StageRanks Directions Scale Project

universe u

variable {V J W U : Type u} {E : Type*} [Fintype V] [Fintype J] [Fintype W]
    [Fintype U] [Fintype E] {G : W → SimpleGraph V} {T Z : Finset (W × V)}
    {D : Input (W × V) E U} {tags : J → W → V → Finset E}
    {p : W × V → W × V → Bool} {P : U → J} {w : J → ℝ} {Q : Finset (Option U)}
    {k d : ℕ} {q t β ε : ℝ} {task : J → Payment.Task V k} {X : Finset V}
    {C : W → Bool → SimpleGraph V} {z : E → Bool}
    {F : Fin k → SimpleGraph V} {b : J → Fin k → V → ℕ} {j : Fin k}
    {A : Finset J} {i : W} {v : V} {α : Bool}

lemma last_margin (h : Pool.Large d) {x y : ℝ} (hb : 1/L2 d^100 ≤ β)
    (hx : (d:ℝ)/L2 d^126 ≤ x) (hy : y ≤ (d:ℝ)^((9:ℝ)/10)) :
    (d:ℝ)/L2 d^227 ≤ β/2*x/2 - y := by
  have hp := h.regular.pos
  have hd := h.regular.dpos
  have h₀ : L2 d ^ 227 ≤ (d:ℝ)^((1:ℝ)/10) := by
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
    rw [← pow_mul,← Real.rpow_mul_natCast hd.le,show (1:ℝ)/10*(10:ℕ) = 1 by norm_num,
      Real.rpow_one]
    exact (pow_le_pow_right₀ h.regular.one (by decide : 227 * 10 ≤ 5000)).trans
      (h.separate.trans (Payment.four_le h))
  have h₁ : y ≤ d/L2 d^227 := by
    refine hy.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    refine le_trans (mul_le_mul_of_nonneg_left h₀ (by positivity)) ?_
    rw [← Real.rpow_add hd,show (9:ℝ)/10 + 1/10 = 1 by norm_num,Real.rpow_one]
  have h₂ : 2 * (d / L2 d^227) ≤ β/2*x/2 := by
    have hm : 0 ≤ β := (by positivity : 0 ≤ 1/L2 d^100).trans hb
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul (div_le_div_of_nonneg_right hb (by norm_num)) hx (by positivity)
        (by positivity)) (by norm_num))
    field_simp
    linarith only [h.regular.scale]
  linarith only [h₁,h₂]

variable {Y : Type u} {a : Y}
    {B : Y → ↥T → Finset E} {sample : Y → Finset ↥T} {σ : Y → ↥T → ℝ} {err : Y → ℝ}

omit [Fintype J] in
theorem from_kept (hd : Pool.Large d) (hb : 1/L2 d^100 ≤ β)
    (h : Project.Result G D tags p P w Z Q d k q t β ε task X C z)
    (ha : Awards T σ sample P β ε Z Q)
    (ok : Scores.OK (read sample Z B) (fun _ ↦ pointsAt D) err z)
    (hc : C i α = F j)
    (hs : ∀ x ∈ sample a, x.val.1 = i)
    (he : ∀ x ∈ sample a, ∀ e ∈ B a x, (D.place e).1 = x.val)
    (hg : ∀ x ∈ sample a, σ a x = ∑ e ∈ B a x, pointsAt D e)
    (hm : ∀ x ∈ sample a, ((B a x).filter fun e ↦ z e = α).card = ∑ l ∈ A, b l j x.val.2)
    (hr : ∀ x ∈ sample a, ∀ u, Returning (F j) (occupied b j A) (window d) x.val.2 u →
      p (i,x.val.2) (i,u) = true)
    (hx : (d:ℝ)/L2 d^126 ≤ ∑ x ∈ sample a, σ a x)
    (hy : err a ≤ (d:ℝ)^((9:ℝ)/10)) :
    (d:ℝ)/L2 d^227 ≤ (starts F b j A d).card :=
  (last_margin hd hb hx hy).trans ((kept_score ha he hg ok α).trans (score_child h hc hs he hm hr))

end LinearArboricity.Terminal.Outlet
