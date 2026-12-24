import LinearArboricity.FullPrimeBins
import LinearArboricity.FullPrimeRun
import LinearArboricity.PrimePrepare

/-! The separation cost is chosen so each group now holds at most
two sockets per class, and similarly at each site. -/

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

structure Ready (σ : Spec V) (S : Bag V) (F D : SimpleGraph V)
    (Y : Finset V) (p z : ℕ) : Prop where
  few : Few F D Y p z
  space : ∀ x, F.degree x + (row σ S x).card ≤ 2*z
  small : Small σ S 2

omit [Fintype I] in
theorem bin_down (b : Books G H L M X A μ N s T U Y F)
    (hc : Fintype.card J * (2^l*z) = k)
    (hf : ∀ j, F j ≤ D j)
    (hR : Distribution S R)
    (hb : ∀ j, Bins σ (R j) w (F j) (red (D j) Y p) o (2^l*z) (2^l)) :
    ∃ (Q : Type u) (_ : Fintype Q) (W E : Q → SimpleGraph V) (Z : Q → Bag V),
      Distribution S Z ∧
      Fintype.card Q * z = k ∧ Books G H L M X A μ N s T U Y W ∧
      ∀ j, Ready σ (Z j) (W j) (E j) Y p z := by
  induction l generalizing J with
  | zero =>
    simp only [pow_zero,one_mul] at hc hb
    refine ⟨J,inferInstance,F,D,R,hR,hc,b,fun j =>
      ⟨⟨hf j,(hb j).graph.degree,fun x => ?_⟩,
      (hb j).quota.degree (hb j).graph.directed,(hb j).endpoints⟩⟩
    refine (card_le_card ?_).trans ((hb j).graph.endpoints x)
    exact fun _ h => mem_inter.mpr ⟨(mem_filter.mp h).1,
      Separation.critical_mono (hf j) x h⟩
  | succ l ih =>
    rw [pow_succ',mul_assoc] at hc
    simp only [pow_succ',mul_assoc] at hb
    choose C t hC hC' using fun j => (hb j).split
    refine ih (b.bisect hC) (D := fun j => D j.1) ?_ ?_
      (hR.map (fun j => distribute (R j) (t j))) ?_
    · rw [Fintype.card_prod,Fintype.card_bool,mul_assoc]
      exact hc
    · exact fun j => (hC' j.1 j.2).1.trans (hf j.1)
    · exact fun j => (hC' j.1 j.2).2

theorem prepare (h : Input G H L M X A μ N d p k η a)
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
  obtain ⟨l,j,hk,hm,hu⟩ := powers hp hh hz' h.low h.power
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
    coarse h hp hd hw hr ht hm hu he' hs hS hb le_rfl hk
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
