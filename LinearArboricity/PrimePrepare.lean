import LinearArboricity.PrimeScale

/-! The primed case down to the three rounds of prescribed pairs. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Splitting Potential Scale Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {J : Type u} [Fintype J] {F D : J → SimpleGraph V}

theorem Input.prepare (h : Input G H L M X A μ N d p k η a)
    (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hw : LargeWalk p) (hr : 6 ≤ r) (ht : Transfer.Large 6 d)
    (hz : 1 ≤ (z:ℝ)) (hz' : ∃ t : ℕ, z = 2^t)
    (hl : 100000*(z:ℝ) ≤ log p) (he : η ≤ 1/(4096*z)) :
    ∃ (Q : Type u) (_ : Fintype Q) (W E : Q → SimpleGraph V)
      (T U : SimpleGraph V) (Y : Finset V) (s : ℝ),
      Fintype.card Q * z = k ∧ Books G H L M X A μ N s T U Y W ∧
      (∀ j, Few (W j) (E j) Y p z) ∧
      s + 2/log p^3 + 2/log p^3 + 2/log p^3 + 2/log p^3 ≤ 1/log p := by
  have hh : (z:ℝ) ≤ L2 p := by linarith only [hz,hl,hp.log]
  obtain ⟨l,j,hk,hm,hu⟩ := powers hp hh hz' h.low h.power
  have hb : 8*η + 160/log p ≤ 1/64 :=
    (alpha hz hl he).trans (one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hz]))
  have hn : 0 < 2^j*z := Nat.mul_pos (pow_pos (by decide) _)
    (by exact_mod_cast hz)
  have hj : (l:ℝ) ≤ 10*log p :=
    depth_bound ((Nat.le_mul_of_pos_right _ hn).trans (hk.symm.le.trans h.high))
  obtain ⟨J,inst,T,U,Y,F,o,hJ,b,hg⟩ := h.coarse hp hd hw hr ht hm hu hb le_rfl hk
  have hcrit (i) := (hg i).red_bound (b.sub i) hd hj (by exact_mod_cast hn)
    (critical_room hp hd hz hl he hm hj rfl)
  obtain ⟨Q,inst',W,E,hc,b',hf⟩ := b.bin_down hJ (fun i => le_refl (F i))
    (fun i => Binned.beginning (hg i).directed (hg i).quota (hcrit i))
  exact ⟨Q,inst',W,E,T,U,Y,_,hc,b',hf,charges hd hj⟩

end LinearArboricity.Payment.Prime
