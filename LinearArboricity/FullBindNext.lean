import LinearArboricity.FullBindSchedule
import LinearArboricity.FullBindStep

/-! All old separations survive a prescribed round. At most four
additional neighbours of any vertex become blocked. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

variable {m z : ℕ} {Z : Finset V}


namespace RoundBoard
open Sockets

variable {G F : I → SimpleGraph V} {Y : Finset V} {f : I → V → Fin 3}

theorem Scheduled.tied_advance (h : Course b i s A D n)
    {p : RoundBoard b i s A D n (2*k) r z m I U}
    (a : Scheduled p G F Z Y f) (hn : n = ⌊L2 b.d^25⌋₊)
    (he : 2^r*(2*k) = b.ks.get i) (hs : Payment.sep b.w i.val = 2^m*(2*k))
    (hm : m < 3)
    {σ : Spec V} {T₀ : I → Bag V}
    (hclear : ∀ i j e, e ∈ T₀ i → e ∉ (p.graph j).edgeSet)
    (hrow : ∀ i x, (row σ (T₀ i) x).card ≤ 2)
    (hcol : ∀ i c, (col σ (T₀ i) c).card ≤ 2)
    (hfill : ∀ i x, (row σ (T₀ i) x).card ≤ Turn.gaps p.labels p.graph (2*k) i x) :
    ∃ (q : RoundBoard b i s A D n k (r+1) (z+1) (m+1) (I × Bool) U) (Y' : Finset V),
      Scheduled q (G ∘ Prod.fst) (F ∘ Prod.fst) Z Y' (f ∘ Prod.fst) ∧
      ∃ α : I → Dir V, (∀ j b, Separate σ (Balance.piece (T₀ j) (α j) b)) ∧
        ∀ j x b, (q.graph (j,b)).degree x + (Turn.rows q.labels (j,b) x).card +
          (row σ (Balance.piece (T₀ j) (α j) b) x).card ≤ 2*k := by
  let C := fun j => pairs (G j) (F j) b.S Z b.rank (girth b.d)
  let t : Fin 3 := ⟨m,hm⟩
  let R := fun j => request (p.graph j) (C j) (f j) t
  have ha (j) : Request (p.graph j) (R j) (2*k) :=
    (a.schedule j).request _ (i := t) hs
  have hb : Payment.sep b.w i.val ≤ 4*(2*k) :=
    hs.le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show m ≤ 2 by omega)))
  obtain ⟨q,W,hx,hw,hv,hq,hwired⟩ := tied_step h p he hb ha hclear hrow hcol hfill
    (a.tied_choice h hn he hb hm ha)
  refine ⟨q,Y ∪ W,⟨?_,?_,fun j => a.inside j.1,fun j => a.few j.1,fun j => a.schedule j.1,
    fun j => (hq j.1 j.2).1.trans (a.child j.1),?_,?_⟩,hwired⟩
  · rw [hx,a.current,union_assoc]
  · intro x
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans ((Nat.add_le_add (a.recent x) (hw x)).trans_eq (by ring))
  · rintro ⟨j,u⟩ v hv'
    rcases (show v.val < m ∨ v = t by
      by_cases h : v.val < m
      · exact Or.inl h
      · exact Or.inr (Fin.ext (show v.val = m by omega))) with ht|rfl
    · intro x hf
      refine (card_le_card ?_).trans (a.deals j v ht x hf)
      intro y hy
      exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((hq j u).1
        ((mem_neighborFinset _ _ _).mp (mem_inter.mp hy).1)),(mem_inter.mp hy).2⟩
    exact request_deals (C := C j) (i := t) (f := f j)
      (fun x => (card_le_card (pair_sub _ _ _ _ _ _ _)).trans (a.few j x))
      (hq j u).1 (hq j u).2
  rintro ⟨j,u⟩ x
  rw [hx]
  have hdeg (L N : SimpleGraph V) (hs : L ≤ N) (S : Finset V) :
      degIn L S x ≤ degIn N S x := by
    refine card_le_card ?_
    intro y hy
    exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hs
      ((mem_neighborFinset _ _ _).mp (mem_inter.mp hy).1)),(mem_inter.mp hy).2⟩
  have hz := (hdeg _ _ (hq j u).1 p.X).trans (a.blocked j x)
  have ht := (hdeg _ _ (q.sub (j,u)) W).trans (hv x)
  unfold degIn at *
  rw [inter_union_distrib_left]
  exact (card_union_le _ _).trans ((Nat.add_le_add hz ht).trans_eq (by ring))

end RoundBoard

end LinearArboricity.Channel
