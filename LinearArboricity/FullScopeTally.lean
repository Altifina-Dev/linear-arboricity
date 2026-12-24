import LinearArboricity.FullScopeLarge
import LinearArboricity.FullScopeRise

/-! Charges at a single level above cost two. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Fragments Payment Body Terminal.Project Scale

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k d K r m c : ℕ}
    {D : J → Task V k} {a q t : ℝ} {M : J → V → ℕ} {w : U → Bool}


variable {leaf : Fin k → I × Bool} {out : J → Task V k}

lemma marking_total (l : Labels U J I V) (w : U → Bool) (j : J) :
    (∑ e, skew (l.branch w) j e) ≤ ∑ i, skew l j i + 2 * ∑ i, marking l w j i := by
  rw [Fintype.sum_prod_type, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hh := (marking_split l w j i).spread.2.2
  rw [Fintype.sum_bool]
  simpa only [add_zero,abs_of_nonneg (skew_pos _ _ _)] using hh

lemma marking_part (l : Labels U J I V) (w : U → Bool) (j : J) (e : I × Bool) :
    skew (l.branch w) j e ≤ skew l j e.1 + (∑ i, marking l w j i) := by
  obtain ⟨i,b⟩ := e
  have hh := (marking_split l w j i).spread
  refine le_trans ?_ (add_le_add le_rfl (single_le_sum
    (f := marking l w j) (fun i _ => marking_pos l w j i) (mem_univ i)))
  cases b
  · simpa only [add_zero,abs_of_nonneg (skew_pos _ _ _)] using hh.2.1
  · simpa only [add_zero,abs_of_nonneg (skew_pos _ _ _)] using hh.1

lemma compare_up (h : Comparison D (skew (l.branch w)) out leaf d a)
    (hu : ∀ j, ∑ i, Terminal.Project.charge (chosen_at l.tags (fun _ => False) l.flag) l.flag w (j,i) ≤
      2 * (⌈(((Fragments.tagsAt l.tags j).card:ℝ) + Fintype.card I)/(d:ℝ)^3⌉₊ : ℤ))
    (he : Fintype.card I * c = k) (hc : 1 ≤ c)
    (hs : Subjects D d q t) (hb : Book D M d q t (number l) c r)
    (s : Source D M d) (hr : (r:ℝ) ≤ L2 d ^ 2)
    (hk : 0 < k) (hw : ∀ j, weight d (D j).J ≤ (verts (D j).J).card) :
    Comparison D (skew l) out (fun c => (leaf c).1) d (a+24) := by
  have ha (j) : (∑ i, marking l w j i) ≤
      (2:ℝ)*⌈(((Fragments.tagsAt l.tags j).card:ℝ) + Fintype.card I)/(d:ℝ)^3⌉₊ := by
    simpa only [marking,Int.cast_sum,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using
      (Int.cast_le (R := ℝ)).mpr (hu j)
  have hy (j) := (ha j).trans (flat_fee l he hc hs hb s hr j)
  apply h.up
  · intro j _ i
    have hh : 1 ≤ baseMass d (D j).J := le_max_left _ _
    linarith only [marking_part l w j i,hy j,hh]
  · intro j _
    linarith only [marking_total l w j,hy j]
  · intro j hj
    have hh := (ha j).trans (big_fee l he hc hs hb s hr j hj hk (hw j))
    refine (marking_total l w j).trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring

end LinearArboricity.Channel.Turn
