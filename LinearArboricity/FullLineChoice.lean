import LinearArboricity.FullLineAllocate
import LinearArboricity.FullLineHub

/-! A level with every socket assigned to a child of its own group.
Reading a socket consumes no expander charge. -/

open Finset
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel Balance Splitting Potential

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable {l : Labels U J I V}
    {T E S : I → Bag V} {M : Bag V} {σ : Spec V} {u₀ : Dir V}
    {o : I → V → V → Bool} {c : I → V → V → C}
    {k : ℕ} {f : I → Sym2 V → ℝ} {z : Arc V I U → ℤ}

open Payment Fragments Scale

variable {d K n : ℕ} {D : J → Task V K} {q t : ℝ} {X : Finset V}

structure Safe (σ : Spec V) (w : Dir V) (S : I → Bag V)
    (l : Labels U J I V) (T : I → Bag V) (o : I → V → V → Bool) (k : ℕ) : Prop where
  room : RoomFor σ w S l T o k
  apart : ∀ i, Disjoint (T i) (S i)

theorem choose (h : Subjects D d q t) (hk : 1 ≤ k)
    (hc : Fintype.card I * (2*(k:ℝ)) = K)
    (X : Finset V) (hr : Room (pile l) D (2*k))
    (hw : ∀ i j, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*(2*k)*Body.weight d (D j).J)
    (hn : (n : ℝ) ≤ L2 d^25) (hs : ∀ i, E i ⊆ T i)
    (hq : Safe σ u₀ S l T o (2*k))
    (hf : ∀ i, Flow (E i) M (o i) (1/2) (f i))
    (hm : ∀ i e, e ∈ T i → e ∈ M → e ∈ E i) (c : I → V → V → C) :
    ∃ (Y : I × Bool → Finset (Sym2 V)) (w : U → Bool) (p : I → Dir V),
      (∀ i, Evenly σ (S i) u₀ (1/2) (p i)) ∧
      Safe σ u₀ (children S p) (l.branch w) Y (o ∘ Prod.fst) k ∧
      CheckedTags D l X q t (2*k) d n w ∧ Fits (l.branch w) Y (o ∘ Prod.fst) k ∧
      ∀ i, Divide (T i \ M) (fun b => Y (i,b)) ∧ ∃ b,
        Decides (T i \ M) (f i) b ∧ ∀ r, Y (i,r) = Balance.piece (T i \ M) b r ∧
          Allocated (T i) (E i) M (o i) (c i) (1/2) (Y (i,r)) r k := by
  have hp : (1:ℝ) ≤ 2*k := by exact_mod_cast (show 1 ≤ 2*k by omega)
  obtain ⟨nm,b,x,z,B,hl,hx,hy,hz,hb,hn',hf'⟩ :=
    (panel l (site σ u₀ S E o c) (fun i => (hf i).range) (active S T M)).random h hp hc X hr hw hn
  have ha : Plan l (site σ u₀ S E o c) (active S T M) f z B := hz
  have hq' := ha.room hq.apart hs hq.room hf
  have safe : Safe σ u₀ (children S (pick z)) (l.branch (Channel.mark z)) (Channel.subset T M z)
      (o ∘ Prod.fst) k := by
    refine ⟨hq',?_⟩
    rintro ⟨i,b⟩
    exact (hq.apart i).mono ((filter_subset _ _).trans sdiff_subset) (filter_subset _ _)
  have hc' (i) : Decides (T i \ M) (f i) (pick z i) :=
    fun e he => ha.decides i e (mem_union_left _ he)
  refine ⟨_,_,pick z,ha.evenly hq.apart hs hf,safe,⟨⟨_,inferInstance,nm,b,x,hl,hx,hy,branch_child l nm b x hb⟩,?_⟩,
    hq'.fits,fun i => ⟨piece_divide _ (pick z i),pick z i,hc' i,fun r =>
      ⟨rfl,ha.allocated hq.apart hs hq.room hf hm i r⟩⟩⟩
  intro j
  refine ⟨fee B j,fun i => sum_nonneg fun b _ => Int.cast_nonneg.mpr (hn' _),?_,ha.hubs hn' j⟩
  have hd := h.large
  have h₈ := ((by norm_num : (8:ℝ) ≤ 100).trans (scale_range hd).large).trans
    (scale_range hd).high
  have hw' := (div_nonneg hd.regular.dpos.le (pow_nonneg hd.regular.pos.le 24)).trans
    ((h.sites j).expander.lower hd.regular)
  exact Line.fee_bound hf' j h₈ hw' hp (hc.trans_le (Nat.cast_le.mpr h.stage)) (fun i => hw i j)


end LinearArboricity.Sockets.Line
