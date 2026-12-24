import LinearArboricity.FullPrimeContextCost

/-! Proposition 9.12. The length in the conclusion uses dʹ itself.
The last selection at the auxiliary degree dʹ+2 incurs at most
four fresh blocked vertices per ball of radius two thousand. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Separation Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y W Z : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {i : Fin 3}
    {J : Type u} [Fintype J] {F D E : J → SimpleGraph V} {f : J → V → Fin 3}

variable {σ : Spec V} {S : Bag V} {P : J → Bag V}

open Transfer Protect Sequence Waiting

theorem final_split (h : Context G H L M X A μ N d (p+2) k η a)
    (hd : Transfer.Large 6 d)
    (h0 : Transfer.Large 6 p) (hp : Transfer.Large r (p+2)) (hr : r0*12+1 ≤ r)
    (hg : FinalGroups G H L M X A μ N (p+2) k σ S) :
    ∃ c : Output G H L M X A μ N p k 1, ∃ R, Sockets.Painted σ S c.F R := by
  obtain ⟨J,inst,T,U,Y,s,F,P,b,hc,hs,hP,hR,_,hw0,hg,hw⟩ := hg
  rw [Nat.add_sub_cancel] at hw0
  have hf (j v) : (F j).degree v ≤ 4 := (Nat.le_add_right _ _).trans ((hR j).2 v)
  have he := b.available h
  have hm := h.promote hp ((by decide : 6 ≤ r0*12+1).trans hr)
  obtain ⟨B,C,hb,_,hμ,ho,_,_,hball,_,hc',_⟩ :=
    Free.terminal_prime hd h.scale h.previous hp hr b.receiver he hm
      (fun j => (b.sub j).trans h.ranks.sub) hg hf (b.unique_in h) hw
  have hw' (j i) : Windows (C j i) (survives (clean F Y) (blocked U B)) (Free.window p) 10 := by
    have hu : C j i ≤ F j := ((hc' j).sub i).trans sdiff_le
    exact ((hw0 j).subset hu).after (hu.trans ((b.sub j).trans h.ranks.sub))
      (Free.window_le h0).1 hball
  have ha : log p ≤ log (↑(p+2:ℕ):ℝ) :=
    Real.log_le_log h0.cover.pos (Nat.cast_le.mpr (by omega))
  have htarget : Free.target p ≤ Free.target (p+2) := Nat.ceil_mono
    (mul_le_mul (Nat.cast_le.mpr (by omega)) (pow_le_pow_left₀ h0.pos.le ha 10)
      (by positivity) (Nat.cast_nonneg _))
  have hs' := hs.trans (one_div_le_one_div_of_le h0.pos ha)
  have b' := b.add_level h he (clean_mem F Y) hb hμ ho (C := C) (fun j => two_counts (hc' j))
  let j : Fin k ≃ J × Bool := Fintype.equivOfCardEq (by simp [hc])
  obtain ⟨P',hP',hR'⟩ := Reserve.branch (n := 1) hR hP
    (Q := fun j => F j \ Transfer.moved B)
    (C := C) (fun _ => sdiff_le) (fun i => (hc' i).degree) (fun i => two_counts (hc' i))
  refine ⟨⟨fun i => C (j i).1 (j i).2,_,_,_,b'.receiver,b'.extends_receiver,b'.grows,?_,
    fun i => (hc' (j i).1).degree _,fun i v q hq => htarget.trans_lt ((hc' (j i).1).girth _ v q hq),?_,
    b'.previous.relax Subset.rfl hs',?_⟩,P' ∘ j,hP'.reindex j,
    fun i => (hR' (j i)).1,fun i => (hR' (j i)).2⟩
  · intro e
    rw [b'.account e]
    exact congrArg (_ + ·) (Equiv.sum_comp j (fun q => count (C q.1 q.2) e)).symm
  · intro i
    refine win_mono (hw' (j i).1 (j i).2) ?_
    intro e ha
    obtain ⟨ha,hx⟩ := mem_survives.mp ha
    exact mem_survives.mpr ⟨mem_edgeFinset.mpr (he.sub _ ha),fun v hv hh =>
      (mem_union.mp hh).elim ((mem_survives.mp ha).2 v hv) (hx v hv)⟩
  · intro i
    exact (b'.measures i).trans (mul_le_mul_of_nonneg_right hs'
      ((pow_nonneg hp.pos.le _).trans (h.measures.large i)))

end LinearArboricity.Payment.Prime.Marked
