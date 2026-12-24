import LinearArboricity.PrimeOutput
import LinearArboricity.PrimeBranch

/-! A simultaneous level of coarse splitting in the primed case. -/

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

theorem Books.split (b : Books G H L M X A μ N s T U Y F)
    (h : Input G H L M X A μ N d p k η a)
    (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hw : LargeWalk p) (hr : 6 ≤ r) (ht : Transfer.Large 6 d)
    (hj : (l:ℝ) ≤ 10*log p) (hk : L2 p^2/2 ≤ (2*n:ℕ)) (hu : 2*n ≤ p)
    (hm : 0 < (m:ℝ)) (hb : blockedBound η p l ≤ 1/64)
    (hg : ∀ i, Guard G H (F i) Y a o η p (2*n) m l) :
    ∃ (T' U' : SimpleGraph V) (Y' : Finset V) (F' : J × Bool → SimpleGraph V),
      Books G H L M X A μ N (s+2/log p^3) T' U' Y' F' ∧
      ∀ i, Guard G H (F' i) Y' a o η p n m (l+1) := by
  let q := fun i => packet H (F i) o (2*n)
  have hc (i) := (hg i).active hp hd hj hk hu (b.sub i) (b.free h i) hb
  have he (i j) (e : Sym2 V) (hi : e ∈ (q i).E) (hj : e ∈ (q j).E) : i = j :=
    b.unique h i j e (mem_edgeFinset.mp hi) (mem_edgeFinset.mp hj)
  have hz : (0:ℝ) < (2*n:ℕ) := (by have := hp.regular.pos; positivity :
      0 < L2 p^2/2).trans_le hk
  obtain ⟨P,B,ha,hf,hb',_,hμ,ho,hnear,hc'⟩ :=
    split_packets_prime ht h.scale h.previous h.ranks hd hw hp (shorter hp)
      hm hz (by norm_num : (1:ℝ)/4 ≤ 1/2) (by norm_num) b.receiver hc he (h.promote hd hr)
  have ha' (e) (he : e ∈ P) : ∃ i, e ∈ (F i).edgeSet := by
    obtain ⟨i,hi⟩ := hf _ he
    exact ⟨i,mem_edgeFinset.mp hi⟩
  have ha'' : Round G U P (fun _ : Empty => fun _ => 0) ∅ p B :=
    ⟨hnear,fun i => i.elim,by simp⟩
  have htt := ha''.neighbors ha (le_sup_right.trans b.receiver.sub) le_rfl
  choose C hC hC' using fun i => divide ha (b.sub i) (hg i).directed (hg i).quota (hc' i)
  have hy : 0 ≤ blockedBound η p l := by
    have := h.nonneg hd
    unfold blockedBound toll
    positivity
  refine ⟨_,_,_,_,b.step h ha ha' hb' hμ ho hC,?_⟩
  rintro ⟨i,j⟩
  obtain ⟨hs,hq,hc⟩ := hC' i j
  exact (hg i).step hp hd hj hk (b.sub i) h.ranks.sub htt hy (hb.trans (by norm_num)) hs hq hc

end LinearArboricity.Payment.Prime
