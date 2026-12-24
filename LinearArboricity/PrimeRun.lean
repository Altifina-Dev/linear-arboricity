import LinearArboricity.PrimeLevel

/-! Iterate the coarse halving down to the prescribed power of two. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Splitting Potential Scale Terminal Transfer

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {J : Type u} [Fintype J] {F : J → SimpleGraph V}

lemma depth_bound (h : 2^l ≤ p) : (l:ℝ) ≤ 10*log p := by
  have hh : (2:ℝ)^l ≤ p := by exact_mod_cast h
  have he := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at he
  have ht : 1/2 ≤ log (2:ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at this
    linarith
  linarith only [he,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) l),
    Nat.cast_nonneg (α := ℝ) l]

lemma charges (hd : Transfer.Large r p) (hj : (l:ℝ) ≤ 10*log p) :
    (l:ℝ)*(2/log p^3) + 2/log p^3 + 2/log p^3 + 2/log p^3 + 2/log p^3 ≤
      1/log p := by
  have := hd.pos
  field_simp
  nlinarith only [hj,hd.log]

theorem Input.coarse (h : Input G H L M X A μ N d p k η a)
    (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hw : LargeWalk p) (hr : 6 ≤ r) (ht : Transfer.Large 6 d)
    (hm : L2 p^2/2 ≤ m) (hm' : (m:ℝ) ≤ L2 p^2)
    (hb : 8*η + 160/log p ≤ 1/64)
    (hn : m ≤ n) (hk : k = 2^l*n) :
    ∃ (J : Type u) (_ : Fintype J) (T U : SimpleGraph V) (Y : Finset V) (F : J → SimpleGraph V) (o : V → V → Bool),
      Fintype.card J * n = k ∧ Books G H L M X A μ N ((l:ℝ)*(2/log p^3)) T U Y F ∧
      ∀ i, Guard G H (F i) Y a o η p n m l := by
  have hmpos : 0 < (m:ℝ) := (by have := hp.regular.pos; positivity : 0 < L2 p^2/2).trans_le hm
  induction l generalizing n with
  | zero =>
    rw [pow_zero,one_mul] at hk
    subst n
    obtain ⟨o,ho⟩ := h.guard hp hd hmpos hm'
    refine ⟨ULift.{u} Unit,inferInstance,L,M,X,fun _ => H,o,by simp,?_,fun _ => ho⟩
    simpa only [Nat.cast_zero,zero_mul] using h.start
  | succ l ih =>
    have hk' : k = 2^l*(2*n) := by rw [hk,pow_succ,mul_assoc]
    obtain ⟨J,inst,T,U,Y,F,o,hJ,b,hg⟩ := ih (n := 2*n) (by omega) hk'
    have hnk : 2*n ≤ k := by rw [hk']; exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    have hnn : 0 < m := by exact_mod_cast hmpos
    have hll : 2^l ≤ k := by
      rw [hk']
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hj := depth_bound (hll.trans h.high)
    have hbb : blockedBound η p l ≤ 1/64 := (add_le_add_left (toll_le hd hj) _).trans hb
    obtain ⟨T',U',Y',F',b',hg'⟩ := b.split h hp hd hw hr ht hj
      (hm.trans (Nat.cast_le.mpr (by omega))) (hnk.trans h.high) hmpos hbb hg
    refine ⟨J × Bool,inferInstance,T',U',Y',F',o,?_,?_,hg'⟩
    · rw [Fintype.card_prod,Fintype.card_bool,mul_assoc,hJ]
    · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact b'

end LinearArboricity.Payment.Prime
