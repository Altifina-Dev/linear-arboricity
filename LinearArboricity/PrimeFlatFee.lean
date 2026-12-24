import LinearArboricity.PaymentEndLabels
import LinearArboricity.PrimeFlatChoose

/-! A level without transfers pays only for marked visits. The
absolute side tests give a bound for the sum over all groups of
one expander, keeping the same allowance as the previous rounds. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k d c r n : ℕ}
    {D : J → Task V k} {q t : ℝ} {M : J → V → ℕ}

theorem flat_mass (l : Labels U J I V) (hs : Subjects D d q t)
    (h : Book D M d q t (number l) c r) (s : Source D M d) (hr : (r:ℝ) ≤ L2 d ^ 2)
    (i : I) (j : J) :
    ∑ v, ((pile l j i v).card : ℝ) ≤ 4*c*Body.weight d (D j).J :=
  h.mass hs hr j i (s.union j) (s.apart j) (s.balanced j) (s.size j)

theorem flat_fee (l : Labels U J I V) (he : Fintype.card I * c = k) (hc : 1 ≤ c)
    (hs : Subjects D d q t) (h : Book D M d q t (number l) c r)
    (s : Source D M d) (hr : (r:ℝ) ≤ L2 d ^ 2) (j : J) :
    (2:ℝ)*⌈(((Fragments.tagsAt l.tags j).card:ℝ) + Fintype.card I)/(d:ℝ)^3⌉₊ ≤
      4*baseMass d (D j).J := by
  have hd : 8 ≤ (d:ℝ) := ((by norm_num : (8:ℝ) ≤ 100).trans (scale_range hs.large).large).trans
    (scale_range hs.large).high
  have hw : 0 ≤ Body.weight d (D j).J :=
    sum_nonneg fun _ _ => Body.share_nonneg hs.large.regular _ _
  have hx : ((Fragments.tagsAt l.tags j).card:ℝ) = ∑ i, ∑ v, ((pile l j i v).card : ℝ) := by
    have hh := l.distinct.each (fun _ => true) true j
    simpa [uses,Fragments.mult,Fragments.fiber,pile_size,Labels.tags] using hh.symm
  have hh : (Fintype.card I:ℝ) * c ≤ d := by exact_mod_cast he.le.trans hs.stage
  have hy : (Fintype.card I:ℝ) ≤ d := by
    exact_mod_cast (Nat.le_mul_of_pos_right _ hc).trans (he.le.trans hs.stage)
  unfold baseMass
  rw [show (4:ℝ) = 2*2 by norm_num,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply two_fees hd
  rw [hx]
  have hz := sum_le_sum (s := univ) (fun i _ => flat_mass l hs h s hr i j)
  rw [sum_const,card_univ,nsmul_eq_mul] at hz
  linarith only [hz,mul_le_mul_of_nonneg_right hh hw,hy,hd]

end LinearArboricity.Channel
