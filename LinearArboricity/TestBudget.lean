import LinearArboricity.FamilyCost
import LinearArboricity.LawCuts
import LinearArboricity.WaitingJointly

/-! Payment of the four error probabilities and the extra exclusions
at cost two. -/

open Real Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Sampling LocalLemma

universe u

variable {W : Type u} [Fintype W] {R d N t r : ℝ} {a : ℕ}

noncomputable def width (R : ℝ) := exp (R/16)

theorem Range.spend (h : Range R d) (hu : N ≤ width R) :
    Cost N (width R) R (allowance d / 8) (allowance d) := by
  refine h.cost (exp_pos _).le ?_
  apply (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans
  unfold width
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem Range.matrix (h : Range R d) (hu : N ≤ width R)
    (hn : 0 ≤ N) (hr : 1 ≤ r) (ht : R^4 ≤ √t) (hs : r^22 ≤ R) :
    N * width R * exp (-(√t/(2*r^22))) ≤ allowance d / 8 := by
  have hp := zero_lt_one.trans_le h.one
  have hr' := zero_lt_one.trans_le hr
  apply le_trans _ (h.spend hu).total
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hn (exp_pos _).le)
  rw [exp_le_exp,neg_div,neg_le_neg_iff,div_le_div_iff₀ (by norm_num) (by positivity)]
  calc
    _ ≤ R*(2*R) := by gcongr
    _ = R^2*2 := by ring
    _ ≤ √t*4 := by
      have hh := (pow_le_pow_right₀ h.one (by decide : 2 ≤ 4)).trans ht
      gcongr
      norm_num

def Checked (d : ℝ) (P : (W → Bool) → Prop) :=
  RootTests (fun _ : W => coin (1/2)) P (allowance d/8) (allowance d)

variable {P Q S F B : (W → Bool) → Prop}

theorem four (h : Range R d) (hp : Checked d P) (hq : Checked d Q) (hs : Checked d S)
    (hf : Checked d F) (hb : DirectTests (fun _ : W => coin (1/2)) B N a)
    (hn : N ≤ allowance d/4) (ha : (a : ℝ) ≤ d^5) :
    ∃ x, P x ∧ Q x ∧ S x ∧ F x ∧ B x := by
  have hd := h.dpos
  have hc : 0 ≤ allowance d := by unfold allowance; positivity
  have h1 : (a : ℝ)*allowance d ≤ 1/8 := by
    refine (mul_le_mul_of_nonneg_right ha hc).trans ?_
    have hl := h.large.trans h.high
    have hh : 8 ≤ d^5 := (by norm_num : (8 : ℝ) ≤ 100^5).trans (by gcongr)
    rw [allowance,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
  have h2 : allowance d ≤ 1/4 := by
    rw [allowance]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (4 : ℝ) ≤ 100^10).trans (pow_le_pow_left₀
      (by norm_num) (h.large.trans h.high) _)
  unfold Checked at *
  obtain ⟨x,_,⟨⟨⟨hp',hq'⟩,hs'⟩,hf'⟩,hb'⟩ := jointly
    (((hp.and hq).and hs).and hf) hb
    (fun _ => coin_pos (by norm_num) (by norm_num)) (fun _ => coin_sum _) hc
    (by linarith only [hn,h1,h2]) (by linarith only [hn])
  exact ⟨x,hp',hq',hs',hf',hb'⟩

theorem no_extra : DirectTests (fun _ : W => coin (1/2)) (fun _ => True) 0 0 := by
  refine ⟨ULift.{u} Empty,inferInstance,fun _ => ∅,fun _ _ => 0,
    fun i => i.down.elim,fun i => i.down.elim,fun i => i.down.elim,?_,by simp⟩
  simp

end LinearArboricity.Fragments
