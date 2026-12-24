import LinearArboricity.FullProtectFloor

/-! Each scalar test has two signs. The lower estimate lets us
use the mass of a single side in each group as its own allowance. -/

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

theorem side_eighth (h : Pool.Large d) (hr : (r:ℝ) ≤ L2 d ^ 2)
    {w z : ℝ} (hz : 0 ≤ z) (hw : z / L2 d ^ 12 ≤ w) :
    r * (L2 d^12 / L4 d * z) ≤ w/8 := by
  have hp := h.regular.pos
  have hl := h.pos
  refine le_trans ?_ (div_le_div_of_nonneg_right hw (by norm_num))
  apply (mul_le_mul_of_nonneg_right hr (by positivity)).trans
  have hh : 8 * L2 d ^ 26 ≤ L4 d := by
    refine le_trans (mul_le_mul_of_nonneg_right (show 8 ≤ L2 d by linarith only
      [h.regular.scale]) (pow_nonneg hp.le 26)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h.regular.one (by decide : 26+1 ≤ 5000)).trans h.separate
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh hz]

theorem Book.side_large (h : Book D M d q t A k r) (hh : Subjects D d q t)
    (hr : (r:ℝ) ≤ L2 d ^ 2) (s : Source D M d)
    (j : J) (hx : Sides (D j).J (D j).A) (i : I) (Y : Finset V)
    (hy : Y = (D j).A ∨ Y = (D j).B) :
    Real.log d ^ 12 ≤ ∑ v ∈ Y, density A k j i v := by
  have ha := (h.scalar j i Y _ (Or.inl ⟨hy,rfl⟩) _ (Or.inl rfl)).error (startDensity K M j)
  simp only [sub_self,mul_zero,sum_const_zero,abs_zero,zero_add] at ha
  have e := (hh.sites j).expander
  have hl := side_eighth hh.large hr (Nat.cast_nonneg _) (e.weight_le hh.large.regular)
  have he := (abs_le.mp (ha.trans hl)).1
  rw [line_sum, sum_sub_distrib] at he
  have hf := (s.balanced j).side_floor hh.large e hh.minimum hx (s.union j) (s.apart j)
  have hb : weight d (D j).J / 4 ≤ ∑ v ∈ Y, startDensity K M j v := by
    rcases hy with rfl | rfl
    · exact hf.1
    · exact hf.2
  linarith only [he,hb,weight_eighth hh.large e]

noncomputable def onSide (D : J → Task V K) (A : J → I → V → ℕ) (k : ℝ)
    (b : Bool) (x : J × I) (v : V) :=
  if v ∈ (if b then (D x.1).A else (D x.1).B) then density A k x.1 x.2 v else 0

theorem Book.guard_side (h : Book D M d q t A k r) (hh : Subjects D d q t)
    (hr : (r:ℝ) ≤ L2 d ^ 2) (s : Source D M d)
    (hx : ∀ j, Sides (D j).J (D j).A) (b : Bool) :
    Protect.Measures (onSide D A k b) (fun x => ∑ v, onSide D A k b x v) 1 d := by
  have pm := h.protect hh hr s
  refine ⟨?_,fun _ => le_rfl,?_,?_⟩
  · intro p v
    unfold onSide
    split <;> split <;> first | exact pm.range p v | norm_num
  · rintro ⟨j,i⟩
    unfold onSide
    rw [← sum_filter]
    cases b
    · simpa using h.side_large hh hr s j (hx j) i _ (Or.inr rfl)
    · simpa using h.side_large hh hr s j (hx j) i _ (Or.inl rfl)
  · intro v
    refine le_trans (card_le_card ?_) (pm.overlap v)
    intro p hp
    have hu := (mem_filter.mp hp).2
    unfold onSide at hu
    split at hu <;> split at hu <;> first
      | exact mem_filter.mpr ⟨mem_univ _,hu⟩
      | exact (lt_irrefl _ hu).elim

end LinearArboricity.Fragments
