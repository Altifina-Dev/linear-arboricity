import LinearArboricity.FullPrimeFollow
import LinearArboricity.PrimeBelow

/-! Every final color receives only as many sockets as it has
vacancies, retaining all qualities of the unmarked output. -/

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

theorem finish (b : Books G H L M X A μ N s T U Y F)
    (h : Input G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : r0*12+1 ≤ r)
    (hc : Fintype.card J * 2 = k)
    (hs : s + 2/log p^3 ≤ K/log p)
    (hg : ∀ j, Directions.Girth (F j) (Free.girth p))
    (hf : ∀ j v, (F j).degree v ≤ 4)
    (hP : Distribution S P) (hR : Reserve σ P F 2)
    (hw : ∀ j, Windows (F j) (clean F Y) (Free.window p) 5) :
    ∃ c : Output G H L M X A μ N p k K, ∃ R, Sockets.Painted σ S c.F R := by
  have he := b.eligible h
  have hm := h.promote hp ((by decide : 6 ≤ r0*12+1).trans hr)
  obtain ⟨B,C,hb,_,hμ,ho,_,_,_,_,hc',hw'⟩ :=
    Free.terminal_prime hd h.scale h.previous hp hr b.receiver he hm
      (fun j => (b.sub j).trans h.ranks.sub) hg hf (b.unique h) hw
  have b' := b.step h he (clean_mem F Y) hb hμ ho (C := C) (fun j => two_counts (hc' j))
  let j : Fin k ≃ J × Bool := Fintype.equivOfCardEq (by simp [hc])
  obtain ⟨P',hP',hR'⟩ := Reserve.branch (n := 1) hR hP
    (Q := fun j => F j \ Transfer.moved B)
    (C := C) (fun _ => sdiff_le) (fun i => (hc' i).degree) (fun i => two_counts (hc' i))
  refine ⟨⟨fun i => C (j i).1 (j i).2,_,_,_,b'.receiver,b'.extends_receiver,b'.grows,?_,
    fun i => (hc' (j i).1).degree _,fun i => (hc' (j i).1).girth _,?_,
    b'.previous.relax Subset.rfl hs,?_⟩,P' ∘ j,hP'.reindex j,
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
    exact (b'.measures i).trans (mul_le_mul_of_nonneg_right hs
      ((pow_nonneg hp.pos.le _).trans (h.measures.large i)))

theorem descend (b : Books G H L M X A μ N s T U (W ∪ Z) F)
    (h : Input G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : Transfer.r0*12+1 ≤ r)
    (hs : s + 2/log p^3 ≤ 1/log p)
    (hc : Fintype.card J * (2^l*2) = k)
    (hy : Recent G Z 3)
    (ha : ∀ j, F j ≤ E j)
    (hg : ∀ j, Separated (F j) (E j) univ W (fun _ => 0) (Free.girth p))
    (hP : Distribution S P) (hR : Reserve σ P F (2^l*2))
    (hf : ∀ j v, (F j).degree v ≤ 2*(2^l*2)) :
    ∃ c : Output G H L M X A μ N p k 1, ∃ R, Sockets.Painted σ S c.F R := by
  induction l generalizing J with
  | zero =>
    simp only [pow_zero,one_mul] at hc hf hR
    apply finish b h hd hp hr hc hs _ hf hP hR
    · intro j x y q hq hl
      have hh := (hg j).clean_window hy (by decide) ((b.sub j).trans h.ranks.sub)
        (clean_here F _ j) hq (by rw [hl]; exact (Free.window_le hp).1)
      rwa [hl] at hh
    · exact fun j => (hg j).girth (full_kernel (E j)) (fun _ _ _ _ he => ha j he)
  | succ l ih =>
    rw [pow_succ',mul_assoc] at hc
    have hh (j v) : (F j).degree v ≤ 2*(2*(2^l*2)) := by
      simpa only [pow_succ' (2:ℕ) l,mul_assoc] using hf j v
    choose C hC hC' using fun j => plain (hh j) (by positivity)
    rw [pow_succ',mul_assoc] at hR
    obtain ⟨P',hP',hR'⟩ := hR.branch (C := C) (Q := F) hP (fun _ => le_rfl)
      (fun j i => (hC' j i).2) hC
    refine ih (b.bisect hC) (E := fun j => E j.1) ?_ ?_ ?_ hP' hR' ?_
    · rw [Fintype.card_prod,Fintype.card_bool,mul_assoc]
      exact hc
    · exact fun j => (hC' j.1 j.2).1.trans (ha j.1)
    · exact fun j => (hg j.1).mono (hC' j.1 j.2).1
    · exact fun j => (hC' j.1 j.2).2


end LinearArboricity.Payment.Prime.Marked
