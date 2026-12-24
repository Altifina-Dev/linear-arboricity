import LinearArboricity.ChannelLimit
import LinearArboricity.LawfulPanel
import LinearArboricity.ChannelEdges

/-! A simultaneous directed level. A single assignment determines the
new edge sets, every tag position, and the total charged to each body. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

variable {l a} {z : Arc V I U → ℤ} {B : Node V J I C → ℤ}

variable {T E : I → Finset (Sym2 V)} {o : I → V → V → Bool}
    {M : Finset (Sym2 V)} {c : I → V → V → C}
    {k : ℕ} {H : Node V J I (Option C) → ℤ}

open Potential
open Payment Fragments Scale

variable {d K n : ℕ} {D : J → Task V K} {q t : ℝ} {X : Finset V}

structure CheckedTags (D : J → Task V K) (l : Labels U J I V)
    (X : Finset V) (q t k : ℝ) (d n : ℕ) (w : U → Bool) : Prop where
  good : ∃ (W : Type u) (_ : Fintype W) (name : Arc V I U → W) (bit : Arc V I U → Bool)
      (x : W → Bool), Law (pile l) name k K (fun _ => 12) (8*↑(d^3)) ∧
      LevelTests D d q t k X (pile l) name bit x ∧
      Families (pile l) name bit (fun j => Body.weight d (D j).J) k 12 n x ∧
      ∀ j i v b, (pile (l.branch w) j (i,b) v).card = child (pile l) name bit x j i v b
  trace : ∀ j, ∃ m : I → ℝ, (∀ i, 0 ≤ m i) ∧ (∑ i, m i) ≤ 2*baseMass d (D j).J ∧
    ∀ i, HubSplit (loss l j i) (loss (l.branch w) j (i,true))
      (loss (l.branch w) j (i,false)) (m i) 0

theorem choose (h : Subjects D d q t) (hk : 1 ≤ k)
    (hc : Fintype.card I * (2*(k:ℝ)) = K)
    (X : Finset V) (hr : Room (pile l) D (2*k))
    (hw : ∀ i j, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*(2*k)*Body.weight d (D j).J)
    (hn : (n : ℝ) ≤ L2 d^25) (hs : ∀ i, E i ⊆ T i)
    (hq : Fits l T o (2*k))
    (hf : ∀ i, Flow (E i) M (o i) (1/2) (f i))
    (hm : ∀ i e, e ∈ T i → e ∈ M → e ∈ E i) (c : I → V → V → C) :
    ∃ (Y : I × Bool → Finset (Sym2 V)) (w : U → Bool),
      CheckedTags D l X q t (2*k) d n w ∧ Fits (l.branch w) Y (o ∘ Prod.fst) k ∧
      ∀ i, Divide (T i \ M) (fun b => Y (i,b)) ∧ ∃ b,
        Decides (T i \ M) (f i) b ∧ ∀ r, Y (i,r) = Balance.piece (T i \ M) b r ∧
          Allocated (T i) (E i) M (o i) (c i) (1/2) (Y (i,r)) r k := by
  have hp : (1:ℝ) ≤ 2*k := by exact_mod_cast (show 1 ≤ 2*k by omega)
  obtain ⟨nm,b,x,z,B,hl,hx,hy,hz,hb,hn',hf'⟩ :=
    (panel l (bins E o c) (fun i => (hf i).range) (sets T M)).random h hp hc X hr hw hn
  have ha : Plan l (bins E o c) (sets T M) f z B := hz
  refine ⟨_,_,⟨⟨_,inferInstance,nm,b,x,hl,hx,hy,branch_child l nm b x hb⟩,?_⟩,
    ha.fits hs hq hf,fun i => ⟨piece_divide _ (pick z i),pick z i,ha.decides i,fun r =>
      ⟨rfl,ha.allocated hs hq hf hm i r⟩⟩⟩
  intro j
  refine ⟨fee B j,fun i => sum_nonneg fun b _ => Int.cast_nonneg.mpr (hn' _),?_,ha.hubs hn' j⟩
  have hd := h.large
  have h₈ := ((by norm_num : (8:ℝ) ≤ 100).trans (scale_range hd).large).trans
    (scale_range hd).high
  have hw' := (div_nonneg hd.regular.dpos.le (pow_nonneg hd.regular.pos.le 24)).trans
    ((h.sites j).expander.lower hd.regular)
  exact fee_bound hf' j h₈ hw' hp (hc.trans_le (Nat.cast_le.mpr h.stage)) (fun i => hw i j)

end LinearArboricity.Channel
