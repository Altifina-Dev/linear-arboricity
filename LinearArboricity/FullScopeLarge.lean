import LinearArboricity.WaitingHalveAccounts
import LinearArboricity.PrimeFlatFee

/-! For a large expander retain the full denominator in the
rounding estimate when passing from cost k to cost two. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k d c r n : ℕ}
    {D : J → Task V k} {q t : ℝ} {M : J → V → ℕ}


lemma big_fee (l : Labels U J I V) (he : Fintype.card I * c = k) (hc : 1 ≤ c)
    (hs : Subjects D d q t) (h : Book D M d q t (number l) c r)
    (s : Source D M d) (hr : (r:ℝ) ≤ L2 d ^ 2) (j : J) (hj : ¬ (D j).Small d)
    (hk : 0 < k) (hw₀ : Body.weight d (D j).J ≤ (Body.verts (D j).J).card) :
    (2:ℝ)*⌈(((Fragments.tagsAt l.tags j).card:ℝ) + Fintype.card I)/(d:ℝ)^3⌉₊ ≤
      12*k*(Body.verts (D j).J).card/(d:ℝ)^3 := by
  let n : ℝ := (Body.verts (D j).J).card
  have hd : (1:ℝ) ≤ d := by linarith only [(scale_range hs.large).large,(scale_range hs.large).high]
  have hd' : 0 < (d:ℝ)^3 := pow_pos (zero_lt_one.trans_le hd) _
  have hn : (d:ℝ)^3 ≤ n := by unfold n; exact_mod_cast (not_le.mp hj).le
  have h₁ : 1 ≤ n := (one_le_pow₀ hd).trans hn
  have hw : Body.weight d (D j).J ≤ n := hw₀
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb : (Fintype.card I:ℝ) ≤ k := by
    exact_mod_cast (Nat.le_mul_of_pos_right _ hc).trans he.le
  have hp := hb.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h₁)
  have hx : ((Fragments.tagsAt l.tags j).card:ℝ) = ∑ i, ∑ v, ((pile l j i v).card : ℝ) := by
    have hh := l.distinct.each (fun _ => true) true j
    simpa [uses,Fragments.mult,Fragments.fiber,pile_size,Labels.tags] using hh.symm
  have hz := sum_le_sum (s := univ) (fun i _ => flat_mass l hs h s hr i j)
  rw [sum_const,card_univ,nsmul_eq_mul] at hz
  have he' : (Fintype.card I:ℝ)*c = k := by exact_mod_cast he
  rw [← hx,show (Fintype.card I:ℝ) * (4*c*Body.weight d (D j).J) =
      4*((Fintype.card I:ℝ)*c)*Body.weight d (D j).J by ring,he'] at hz
  let x := (((Fragments.tagsAt l.tags j).card:ℝ) + Fintype.card I)
  have he₁ : x ≤ 5*k*n := by
    unfold x
    linarith only [hz,hp,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) k)]
  have he₂ := hn.trans (le_mul_of_one_le_left (zero_le_one.trans h₁) ht)
  refine (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
    (show 0 ≤ x / (d:ℝ)^3 by unfold x; positivity)).le (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [show x / (d:ℝ)^3 + 1 = (x+(d:ℝ)^3)/(d:ℝ)^3 by
    rw [add_div x ((d:ℝ)^3),div_self hd'.ne']]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd'.le
  change _ ≤ 12*k*n
  linarith only [he₁,he₂]

end LinearArboricity.Channel
