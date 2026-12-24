import LinearArboricity.PrimeStart

/-! The two induction estimates for a primed branch. The small
blocked proportion is measured relative to k at both copies. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Splitting Potential Scale Terminal

universe u

variable {V : Type u} [Fintype V] {p k r l m : ℕ}
    {G H L M T U F : SimpleGraph V} {X Y : Finset V}
    {a : V → V → ℕ} {η : ℝ} {o : V → V → Bool}

lemma copy_low (hp : Pool.Large p) (k : ℕ) :
    (k:ℝ)/(4*L2 p)-8 ≤ k := by
  have hh : 1 ≤ 4*L2 p := by linarith only [hp.regular.one]
  exact (sub_le_self _ (by norm_num)).trans (div_le_self (Nat.cast_nonneg _) hh)

lemma Guard.active (h : Guard G H F Y a o η p k m l)
    (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hj : (l:ℝ) ≤ 10*log p) (hk : L2 p^2/2 ≤ k) (hu : k ≤ p)
    (hs : F ≤ H) (ho : ∀ e ∈ F.edgeSet, e ∉ M.edgeSet)
    (hb : blockedBound η p l ≤ 1/64) :
    Active G H M p a Y (Free.girth p) l m k (packet H F o k) := by
  refine ⟨?_,h.allowed,fun _ he => ho _ (mem_edgeFinset.mp he)⟩
  change Space G H p a F.edgeFinset (lifted univ o H F.edgeFinset) original Y (fun _ => k)
  refine ⟨lift_projection o (all_kernel hs),
    fun _ => (low_space hp hd hk (copy_low hp k)).1,?_,fun _ => Nat.cast_le.mpr hu,?_,?_⟩
  · intro i
    change kernelDegree univ o H F.edgeFinset i ≤ (k:ℝ)
    rw [← kernel_card (all_kernel hs) h.directed]
    exact Nat.cast_le.mpr (h.quota.size _ _)
  · intro i
    refine (h.neighbors i).trans ?_
    rw [div_eq_mul_one_div,mul_comm (k:ℝ)]
    exact mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
  · intro x i
    exact (h.orient _).trans (out_space hp hd hj hk (copy_low hp k))

lemma Guard.step {C : SimpleGraph V} {j : Bool}
    (h : Guard G H F X a o η p (2*k) m l)
    (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hj : (l:ℝ) ≤ 10*log p) (hk : L2 p^2/2 ≤ (2*k:ℕ))
    (hs : F ≤ H) (hr : H ≤ G) (ht : ∀ v, degIn G Y v ≤ 4)
    (hb : 0 ≤ blockedBound η p l) (hu : blockedBound η p l ≤ 1)
    (hc : C ≤ F) (hq : Quota C.edgeFinset o k)
    (ha : Preserved G H p a F.edgeFinset (lifted univ o H F.edgeFinset)
      original X (fun _ => (2*k : ℕ)) (Free.girth p) l m (2*k : ℕ) (1/2) C.edgeFinset j) :
    Guard G H C (X ∪ Y) a o η p k m (l+1) := by
  have hh : (k : ℝ) = share (1/2) j * ((2*k:ℕ):ℝ) := by rw [halves]; push_cast; ring
  have he : C.edgeFinset ⊆ F.edgeFinset :=
    fun _ h => mem_edgeFinset.mpr (edgeSet_mono hc (mem_edgeFinset.mp h))
  have hl : 1/4 ≤ share (1/2) j := by rw [halves]; norm_num
  have hl' : share (1/2) j ≤ 3/4 := by rw [halves]; norm_num
  refine ⟨h.directed.sub he,hq,?_,?_,?_⟩
  · rw [hh]
    exact ha.allowed
  · intro i
    rw [hh]
    exact out_step hd hj hl hl' (Nat.cast_nonneg _) (h.orient i) (ha.outward i)
  · intro i
    have hu' := obstacles_lift (o := o) (H := H) he i X Y
    have hf := (lift_projection o (all_kernel (hc.trans hs))).obstacles hr Y i
    have hstep : blockedBound η p (l+1) = blockedBound η p l + 16/log p ^ 2 := by
      rw [blockedBound,blockedBound,toll_step,add_assoc]
    rw [hstep]
    refine inherit_fraction hd.log hl hb hu (low_space hp hd hk (copy_low hp _)).1
      (h.neighbors i) (by linarith only [hh]) ?_
    refine le_trans (Nat.cast_le.mpr ((card_le_card hu').trans (card_union_le _ _))) ?_
    rw [Nat.cast_add]
    exact add_le_add (ha.blocked i) (by exact_mod_cast hf.trans (ht _))

end LinearArboricity.Payment.Prime
