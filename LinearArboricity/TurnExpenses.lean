import LinearArboricity.TurnSkew
import LinearArboricity.TurnDecide

/-! Charges accumulated over the three prescribed rounds. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

open Payment Body

variable {K d r m : ℕ} {D : J → Task V K} {f : J → I → ℝ} {a : ℝ} {w : U → Bool}

noncomputable def capDefect (K d : ℕ) (a t : ℝ) :=
  min (K:ℝ) (400*K*t / (d*a) + 1)

def Expenses (D : J → Task V K) (f : J → I → ℝ) (d r m : ℕ) (a : ℝ) :=
  ∀ j, ∃ z t : ℝ, Trace (f j) univ 0 r z t ∧ z ≤ r * (4*baseMass d (D j).J) ∧
    t ≤ m * capDefect K d a (weight d (D j).J)

omit [Fintype J] in
theorem Expenses.weaken {g : J → I → ℝ} (h : Expenses D f d r m a)
    (hg : ∀ j i, |g j i| ≤ |f j i|) : Expenses D g d r m a := by
  intro j
  obtain ⟨z,t,hz,hm,ht⟩ := h j
  refine ⟨z,t,?_,hm,ht⟩
  have hh := hz.relabel (Function.Embedding.refl I) (g j) (hg j)
  rwa [show (univ : Finset I).image (Function.Embedding.refl I) = univ by
    ext i; simp] at hh

omit [Fintype J] in
theorem start_expenses (h : Accounts D l d r) (a : ℝ) :
    Expenses D (skew l) d r 0 a := by
  refine Expenses.weaken (f := loss l) ?_ (fun j i => ?_)
  · intro j
    obtain ⟨z,hz,hu⟩ := h j
    have hh : 0 ≤ baseMass d (D j).J := zero_le_one.trans (le_max_left _ _)
    exact ⟨z,0,hz,hu.trans (mul_le_mul_of_nonneg_left (by linarith only [hh])
      (Nat.cast_nonneg _)),by simp⟩
  · rw [abs_of_nonneg (skew_pos _ _ _),abs_of_nonneg (loss_pos _ _ _)]
    exact skew_le _ _ _

omit [Fintype J] in
theorem Expenses.advance (p : Expenses D (skew l) d r m a) (h : Costs l w D d)
    (hd : 0 < (d:ℝ)) (ha : 0 < a) (hb : a ≤ 4*(k:ℝ)) (hk : 1 ≤ (k:ℝ))
    (hc : Fintype.card I * (k:ℝ) = K) :
    Expenses D (skew (l.branch w)) d (r+1) (m+1) a := by
  intro j
  obtain ⟨z,t,hz,hm,ht⟩ := p j
  obtain ⟨u,v,hu,hv,hu',hv',hs⟩ := h j
  have hh (i : I) : HubSplit (skew l j i) |skew (l.branch w) j (i,true)|
      |skew (l.branch w) j (i,false)| (u i) (v i) := by
    simpa only [abs_of_nonneg (skew_pos _ _ _)] using hs i
  have he := hz.grow _ u v hu (fun i => (hv i).trans (by norm_num)) hh
  refine ⟨_,_,by simpa using he,?_,?_⟩
  · rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add hm hu'
  rw [Nat.cast_succ,add_mul,one_mul]
  apply add_le_add ht
  apply le_min
  · have hh' := sum_le_sum (s := univ) (fun i _ => hv i)
    rw [sum_const,nsmul_eq_mul,card_univ,mul_one] at hh'
    exact hh'.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hk).trans_eq hc)
  apply hv'.trans
  apply add_le_add_right
  rw [div_le_div_iff₀ hd (mul_pos hd ha)]
  have hw : 0 ≤ weight d (D j).J := by
    unfold weight Body.share
    have hu : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from Nat.cast_pos.mp hd)
    exact sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu)
  rw [← hc]
  linarith only [mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (Fintype.card I:ℝ) * weight d (D j).J * d by positivity)]

end LinearArboricity.Channel.Turn
