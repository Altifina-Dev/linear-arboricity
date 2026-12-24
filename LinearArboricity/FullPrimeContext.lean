import LinearArboricity.FullPrimeRadius

/-! Initial data for the stand-alone primed propositions and transfer
accounting under those hypotheses. The number p is the auxiliary
transfer degree bound, two larger than the paper's d'. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Transfer Protect

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}
    {J : Type u} [Fintype J] {F : J → SimpleGraph V} {s : ℝ}
    {P : Finset (Sym2 V)} {B : Finset ↥P}

open Splitting Terminal Sequence

structure Context (G H L M : SimpleGraph V) (X : Finset V) (A : Finset (Finset V))
    (μ : I → V → ℝ) (N : I → ℝ) (d p k : ℕ) (η : ℝ) (a : V → V → ℕ) : Prop where
  scale : p ≤ d
  power : ∃ n : ℕ, k = 2^n
  low : p ≤ 16*k
  high : k ≤ p
  lower : 1 / (log p)^((1:ℝ)/16) ≤ η
  receiver : Transfer.Receiver G L M X
  ranks : LocalOrder G H p a
  unused : ∀ u v, H.Adj u v → ¬(L ⊔ M).Adj u v
  degree : ∀ v, H.degree v ≤ 2*k
  blocked : ∀ v, (degIn H X v:ℝ) ≤ η*p/2
  previous : Watch d 6 A
  measures : Protect.Measures μ N 6 p

lemma Context.once (h : Context G H L M X A μ N d p k η a) (e : Sym2 V) :
    count (L ⊔ M) e + count H e ≤ 1 := by
  by_cases he : e ∈ H.edgeSet
  · have hh : e ∉ (L ⊔ M).edgeSet := by
      revert he
      exact Sym2.inductionOn e (fun x y ha ↦ h.unused x y ha)
    rw [count_zero.mpr hh,zero_add]
    exact count_le _ _
  rw [count_zero.mpr he,add_zero]
  exact count_le _ _

lemma Context.start (h : Context G H L M X A μ N d p k η a) :
    Books G H L M X A μ N 0 L M X (fun _ : ULift.{u} Unit => H) := by
  refine ⟨h.receiver,le_rfl,Subset.rfl,fun _ => ?_,fun _ _ => ?_,fun _ => ?_⟩ <;> simp

namespace Books

variable (b : Books G H L M X A μ N s T U Y F)
    (h : Context G H L M X A μ N d p k η a)
include b

include h

lemma at_most_one (e : Sym2 V) : count (T ⊔ U) e + (∑ j, count (F j) e) ≤ 1 :=
  (b.account e).symm.le.trans (h.once e)

lemma unique_in (i j : J) (e : Sym2 V) (hi : e ∈ (F i).edgeSet)
    (hj : e ∈ (F j).edgeSet) : i = j := by
  by_contra hn
  have ht := sum_le_sum_of_subset (f := fun q => count (F q) e)
    (subset_univ ({i,j} : Finset J))
  rw [sum_pair hn,count_eq.mpr hi,count_eq.mpr hj] at ht
  change 1 + 1 ≤ ∑ j, count (F j) e at ht
  have := b.at_most_one h e
  omega

lemma fresh (i : J) (e : Sym2 V) (he : e ∈ (F i).edgeSet) : e ∉ U.edgeSet := by
  intro hu
  have ha := count_here F i e
  rw [count_eq.mpr he] at ha
  have hb := b.at_most_one h e
  rw [count_eq.mpr (edgeSet_mono (show U ≤ T ⊔ U from le_sup_right) hu)] at hb
  omega

lemma add_counts (he : Eligible G U P p) (hp : ∀ e ∈ P, ∃ i, e ∈ (F i).edgeSet)
    (B : Finset ↥P) (e : Sym2 V) :
    count (L ⊔ M) e + count H e =
      count (enlarge T U B ⊔ remain U B) e + ∑ j, count (F j \ moved B) e := by
  rw [b.account e,enlarged he]
  by_cases hm : e ∈ (moved B).edgeSet
  · obtain ⟨z,_,rfl⟩ := (moved_iff he _).mp hm
    obtain ⟨i,hi⟩ := hp _ z.property
    have ha := count_here F i z.val
    rw [count_eq.mpr hi] at ha
    have hz (j) : count (F j \ moved B) z.val = 0 :=
      count_zero.mpr (by simp [hm])
    rw [count_eq.mpr (edgeSet_mono (show moved B ≤ (T ⊔ U) ⊔ moved B from le_sup_right) hm)]
    simp only [hz,sum_const_zero]
    have := b.at_most_one h z.val
    omega
  · have hh (j) : count (F j \ moved B) e = count (F j) e := by
      simp [count,Splitting.tick,hm]
    simp only [hh]
    congr 1
    simp [count,Splitting.tick,hm]

lemma add_level {C : J → Bool → SimpleGraph V} (he : Eligible G U P p)
    (hp : ∀ e ∈ P, ∃ i, e ∈ (F i).edgeSet)
    (hr : Transfer.Receiver G (enlarge T U B) (remain U B) (Y ∪ blocked U B))
    (hm : ∀ i, ∑ v ∈ blocked U B, μ i v ≤ 2/log p^3 * N i)
    (ho : Loss Y (Y ∪ blocked U B) A (1/log p^3))
    (hc : ∀ j e, count (F j \ moved B) e = count (C j false) e + count (C j true) e) :
    Books G H L M X A μ N (s+2/log p^3) (enlarge T U B) (remain U B)
      (Y ∪ blocked U B) (fun j : J × Bool => C j.1 j.2) := by
  have hd : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p from by
    obtain ⟨n,hn⟩ := h.power
    have := h.high
    have := pow_pos (by decide : 0 < (2:ℕ)) n
    omega)
  have hl : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from by
    exact Nat.succ_le_of_lt (by exact_mod_cast hd)))
  refine ⟨hr,b.extends_receiver.trans (by rw [enlarged he]; exact le_sup_left),
    b.grows.trans subset_union_left,fun e => ?_,
    b.previous.follow (ho.relax Subset.rfl (by gcongr; norm_num)),fun i => ?_⟩
  · rw [b.add_counts h he hp B e,Fintype.sum_prod_type]
    congr 1
    apply sum_congr rfl
    intro j _
    simpa only [Fintype.sum_bool,add_comm] using hc j e
  · rw [add_mul]
    have hs : (Y ∪ blocked U B) \ X ⊆ (Y \ X) ∪ blocked U B := by
      intro v hv
      obtain ⟨hv,hx⟩ := mem_sdiff.mp hv
      exact (mem_union.mp hv).elim (fun hy => mem_union_left _ (mem_sdiff.mpr ⟨hy,hx⟩))
        (mem_union_right _)
    have hn (v) : 0 ≤ μ i v := (h.measures.range i v).1
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun v _ _ => hn v)) ?_
    have ht : (∑ v ∈ (Y \ X) ∪ blocked U B, μ i v) +
        (∑ v ∈ (Y \ X) ∩ blocked U B, μ i v) =
        (∑ v ∈ Y \ X, μ i v) + (∑ v ∈ blocked U B, μ i v) := sum_union_inter
    linarith only [ht,b.measures i,hm i,
      sum_nonneg (s := (Y \ X) ∩ blocked U B) (f := μ i) (fun v _ => hn v)]

end Books
variable {r : ℕ}

lemma Books.available (b : Books G H L M X A μ N s T U Y F)
    (h : Context G H L M X A μ N d p k η a) : Eligible G U (clean F Y) p := by
  refine ⟨h.ranks.degree,b.receiver.matching,?_,?_,?_⟩
  · intro e he
    obtain ⟨j,hj⟩ := clean_mem F Y _ he
    exact edgeSet_mono ((b.sub j).trans h.ranks.sub) hj
  · intro e he v hv
    exact (b.receiver.clear v).mpr ((mem_survives.mp he).2 v hv)
  · intro e he
    obtain ⟨j,hj⟩ := clean_mem F Y _ he
    exact b.fresh h _ _ hj

lemma Context.promote (h : Context G H L M X A μ N d p k η a)
    (hp : Transfer.Large r p) (hr : 6 ≤ r) : Measures μ N r p := by
  refine ⟨h.measures.range,h.measures.bound,h.measures.large,fun v =>
    (h.measures.overlap v).trans (Nat.pow_le_pow_right ?_ hr)⟩
  have := hp.cover.degree
  omega

end LinearArboricity.Payment.Prime
