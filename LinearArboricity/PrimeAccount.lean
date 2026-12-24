import LinearArboricity.PaymentPrime
import LinearArboricity.WaitingFreeTerminal

/-!
Maintain an exact count for every edge throughout the primed
splits. The full index set is doubled at every binary split.
-/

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

structure Books (G H L M : SimpleGraph V) (X : Finset V) (A : Finset (Finset V))
    (μ : I → V → ℝ) (N : I → ℝ) (s : ℝ)
    (T U : SimpleGraph V) (Y : Finset V) (F : J → SimpleGraph V) : Prop where
  receiver : Transfer.Receiver G T U Y
  extends_receiver : L ⊔ M ≤ T ⊔ U
  grows : X ⊆ Y
  account : ∀ e : Sym2 V, count (L ⊔ M) e + count H e =
    count (T ⊔ U) e + ∑ j, count (F j) e
  previous : Loss X Y A s
  measures : ∀ i, ∑ v ∈ Y \ X, μ i v ≤ s * N i

lemma Input.once (h : Input G H L M X A μ N d p k η a) (e : Sym2 V) :
    count (L ⊔ M) e + count H e ≤ 1 := by
  by_cases he : e ∈ H.edgeSet
  · have hh : e ∉ (L ⊔ M).edgeSet := by
      revert he
      exact Sym2.inductionOn e (fun x y ha ↦ h.unused x y ha)
    rw [count_zero.mpr hh,zero_add]
    exact count_le _ _
  rw [count_zero.mpr he,add_zero]
  exact count_le _ _

lemma Input.start (h : Input G H L M X A μ N d p k η a) :
    Books G H L M X A μ N 0 L M X (fun _ : ULift.{u} Unit => H) := by
  refine ⟨h.receiver,le_rfl,Subset.rfl,fun _ => ?_,fun _ _ => ?_,fun _ => ?_⟩ <;> simp

namespace Books

variable (b : Books G H L M X A μ N s T U Y F)
    (h : Input G H L M X A μ N d p k η a)
include b

omit [Fintype I] in
lemma sub (j : J) : F j ≤ H := by
  intro x y he
  have ha := count_here F j s(x,y)
  rw [count_eq.mpr (show s(x,y) ∈ (F j).edgeSet from he)] at ha
  have hb := count_sub b.extends_receiver s(x,y)
  exact count_eq.mp (show count H s(x,y) = 1 from by
    have := count_le H s(x,y)
    have := b.account s(x,y)
    omega)

include h

lemma once (e : Sym2 V) : count (T ⊔ U) e + (∑ j, count (F j) e) ≤ 1 :=
  (b.account e).symm.le.trans (h.once e)

lemma unique (i j : J) (e : Sym2 V) (hi : e ∈ (F i).edgeSet)
    (hj : e ∈ (F j).edgeSet) : i = j := by
  by_contra hn
  have ht := sum_le_sum_of_subset (f := fun q => count (F q) e)
    (subset_univ ({i,j} : Finset J))
  rw [sum_pair hn,count_eq.mpr hi,count_eq.mpr hj] at ht
  change 1 + 1 ≤ ∑ j, count (F j) e at ht
  have := b.once h e
  omega

lemma free (i : J) (e : Sym2 V) (he : e ∈ (F i).edgeSet) : e ∉ U.edgeSet := by
  intro hu
  have ha := count_here F i e
  rw [count_eq.mpr he] at ha
  have hb := b.once h e
  rw [count_eq.mpr (edgeSet_mono (show U ≤ T ⊔ U from le_sup_right) hu)] at hb
  omega

omit b h in
lemma moved_iff (he : Eligible G U P p) (e : Sym2 V) :
    e ∈ (moved B).edgeSet ↔ ∃ z ∈ B, z.val = e :=
  Sym2.inductionOn e (fun _ _ => moved_adj he)

omit b h in
lemma enlarged (he : Eligible G U P p) (T : SimpleGraph V) (B : Finset ↥P) :
    enlarge T U B ⊔ remain U B = (T ⊔ U) ⊔ moved B := by
  rw [he.expand]
  simp only [moved,Cycles.joins,bot_sup_eq]
  ac_rfl

lemma account_step (he : Eligible G U P p) (hp : ∀ e ∈ P, ∃ i, e ∈ (F i).edgeSet)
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
    have := b.once h z.val
    omega
  · have hh (j) : count (F j \ moved B) e = count (F j) e := by
      simp [count,Splitting.tick,hm]
    simp only [hh]
    congr 1
    simp [count,Splitting.tick,hm]

lemma step {C : J → Bool → SimpleGraph V} (he : Eligible G U P p)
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
  · rw [b.account_step h he hp B e,Fintype.sum_prod_type]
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
end LinearArboricity.Payment.Prime
