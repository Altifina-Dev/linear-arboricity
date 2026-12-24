import LinearArboricity.FullPrimeContextRun

/-! Passage to the separation cost for any initial dyadic cost
from one eighth of the stated degree up to the stated degree. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Splitting Potential Scale Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {σ : Spec V} {S : Bag V} {w : Dir V} {z : ℕ}
    {J : Type u} [Fintype J] {F D : J → SimpleGraph V} {R : J → Bag V}

lemma local_powers (hp : Pool.Large p) (hz : z ≤ L2 p)
    (hz' : ∃ t : ℕ, z = 2^t) (hk : p ≤ 16*k) (hk' : ∃ t : ℕ, k = 2^t) :
    ∃ l j : ℕ, k = 2^l*(2^j*z) ∧ L2 p ^ 2/2 ≤ (↑(2^j*z : ℕ) : ℝ) ∧
      (↑(2^j*z : ℕ) : ℝ) ≤ L2 p^2 := by
  let a := Nat.log 2 ⌊L2 p ^ 2⌋₊
  let b : ℕ := 2^a
  have hb : (b:ℝ) ≤ L2 p^2 := by
    apply Nat.le_floor_iff (by positivity : 0 ≤ L2 p^2) |>.mp
    exact Nat.pow_log_le_self _ (Nat.floor_pos.mpr (one_le_pow₀ hp.regular.one)).ne'
  have ha : L2 p ^ 2/2 ≤ (b:ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊L2 p ^ 2⌋₊
    change ⌊L2 p ^ 2⌋₊ < 2^(a+1) at hh
    rw [pow_succ 2 a] at hh
    exact (Nat.floor_lt (by positivity : 0 ≤ L2 p^2)).mp hh |>.le.trans_eq
      (by rw [Nat.cast_mul,Nat.cast_ofNat])
  have hc : L2 p^3 ≤ (p:ℝ) := (pow_le_pow_right₀ hp.regular.one
    (by decide : 3 ≤ 5000)).trans (hp.separate.trans (Payment.four_le hp))
  have hk'' : (p:ℝ) ≤ 16*k := by exact_mod_cast hk
  have hbk : b ≤ k := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [pow_succ'] at hc
    linarith only [hb,hc,hk'',mul_le_mul_of_nonneg_right hp.regular.scale (sq_nonneg (L2 p))]
  have hzb : z ≤ b := by
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [hz,ha,mul_le_mul_of_nonneg_right hp.regular.scale hp.regular.pos.le,
      hp.regular.pos]
  obtain ⟨i,rfl⟩ := hk'
  obtain ⟨j,rfl⟩ := hz'
  have hi : a ≤ i := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbk
  have hj : j ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hzb
  refine ⟨i-a,a-j,?_⟩
  rw [← pow_add,Nat.sub_add_cancel hj,← pow_add,Nat.sub_add_cancel hi]
  exact ⟨rfl,ha,hb⟩

theorem local_prepare (h : Context G H L M X A μ N d p k η a)
    (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hw : LargeWalk p) (hr : 6 ≤ r) (ht : Transfer.Large 6 d)
    (hz : 1 ≤ (z:ℝ)) (hz' : ∃ t : ℕ, z = 2^t)
    (hl : 100000*(z:ℝ) ≤ log p) (he : 2*η ≤ 1/(4096*z))
    (hs : ∀ v, H.degree v + (row σ S v).card ≤ 2*k) (hS : Small σ S (η^4*p+100)) :
    ∃ (Q : Type u) (_ : Fintype Q) (W E : Q → SimpleGraph V)
      (T U : SimpleGraph V) (Y : Finset V) (s : ℝ) (Z : Q → Bag V), Distribution S Z ∧
      Fintype.card Q * z = k ∧ Books G H L M X A μ N s T U Y W ∧
      (∀ j, Ready σ (Z j) (W j) (E j) Y p z) ∧
      s + 2/log p^3 + 2/log p^3 + 2/log p^3 + 2/log p^3 ≤ 1/log p := by
  have hh : (z:ℝ) ≤ L2 p := by linarith only [hz,hl,hp.log]
  obtain ⟨l,j,hk,hm,hu⟩ := local_powers hp hh hz' h.low h.power
  have hb : 8*(2*η) + 160/log p ≤ 1/64 :=
    (alpha hz hl he).trans (one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hz]))
  have hn : 0 < 2^j*z := Nat.mul_pos (pow_pos (by decide) _)
    (by exact_mod_cast hz)
  have hj : (l:ℝ) ≤ 10*log p :=
    depth_bound ((Nat.le_mul_of_pos_right _ hn).trans (hk.symm.le.trans h.high))
  have hη := h.nonneg hd
  have he' : 8*η ≤ 1/4 :=
    by linarith only [hb,show 0 ≤ 160/log p by have := hd.pos; positivity]
  obtain ⟨J,inst,T,U,Y,F,o,R,w,hR,hJ,b,hg⟩ :=
    local_coarse h hp hd hw hr ht hm hu he' hs hS hb le_rfl hk
  have hcrit := critical_room hp hd hz hl he hm hj (show 2^j*z = 2^j*z from rfl)
  have hy : 0 ≤ blockedBound (2*η) p l := by
    have := hd.pos
    unfold blockedBound toll
    positivity
  have hx (i) := ((hg i).plain hy).red_bound (b.sub i) hd hj (by exact_mod_cast hn) hcrit
  have hS' (i) : Small σ (R i) (↑(2^j:ℕ) : ℝ) := by
    have hr : 100 ≤ (excess p : ℝ) := by
      exact le_trans (by linarith only [hd.log] : 100 ≤ log p)
        ((by simpa using pow_le_pow_right₀ hp.growth.log_degree.le (by decide : 1 ≤ 75) :
          log p ≤ log p ^ 75).trans (Nat.le_ceil _))
    have ht : 8*η ≤ blockedBound (2*η) p l := by
      have hh : 0 ≤ toll p l := by have := hd.pos; unfold toll; positivity
      unfold blockedBound
      linarith
    have hb' : 8*η*(2^j*z:ℕ)+100 ≤ (↑(2^j:ℕ) : ℝ) := by
      linarith only [hr,hcrit,
        mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (2^j*z)),
        mul_nonneg hy (Nat.cast_nonneg (α := ℝ) (2^j*z))]
    exact ⟨fun v => ((hg i).small.site v).trans hb',fun c => ((hg i).small.cls c).trans hb'⟩
  obtain ⟨Q,inst',W,E,Z,hZ,hc,b',hf⟩ := bin_down b hJ (fun i => le_refl (F i)) hR
    (fun i => Bins.beginning (hg i).directed (hg i).quota (hS' i) (hx i))
  exact ⟨Q,inst',W,E,T,U,Y,_,Z,hZ,hc,b',hf,charges hd hj⟩

end LinearArboricity.Payment.Prime.Marked
