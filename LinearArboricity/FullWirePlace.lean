import LinearArboricity.FullWireSpec

/-! Rank the deleted edges at each site and place them in the first
vacancies. Different sockets always use different darts, including
when both members of a class are at the same vertex. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Channel Channel.Turn

universe u

variable {V J I U : Type u} [Fintype V] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k : ℕ}
    {σ : Spec V} {S : I → Bag V}

structure Placement (σ : Spec V) (S : I → Bag V) (l : Labels U J I V)
    (H : I → SimpleGraph V) (k : ℕ) where
  index : I → Sym2 V → ℕ
  low : ∀ i e, e ∈ S i → index i e < 2
  fits : ∀ i e, e ∈ S i → index i e < gaps l H k i (σ.site e)
  inj : ∀ i e d, e ∈ S i → d ∈ S i → σ.site e = σ.site d → index i e = index i d → e = d

lemma place (hr : ∀ i x, (row σ (S i) x).card ≤ 2)
    (hf : ∀ i x, (row σ (S i) x).card ≤ gaps l H k i x) :
    Nonempty (Placement σ S l H k) := by
  let rank (i : I) (x : V) (e : Sym2 V) : ℕ :=
    if h : e ∈ row σ (S i) x then (Fintype.equivFin ↥(row σ (S i) x) ⟨e,h⟩).val else 0
  have ht (i x e) (h : e ∈ row σ (S i) x) : rank i x e < (row σ (S i) x).card := by
    unfold rank
    rw [dif_pos h]
    simpa using (Fintype.equivFin ↥(row σ (S i) x) ⟨e,h⟩).isLt
  have hi (i x e d) (he : e ∈ row σ (S i) x) (hd : d ∈ row σ (S i) x)
      (hh : rank i x e = rank i x d) : e = d := by
    unfold rank at hh
    rw [dif_pos he,dif_pos hd] at hh
    exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext hh))
  have hs (i e) (he : e ∈ S i) : e ∈ row σ (S i) (σ.site e) := mem_filter.mpr ⟨he,rfl⟩
  refine ⟨⟨fun i e => rank i (σ.site e) e,fun i e he => (ht _ _ _ (hs i e he)).trans_le (hr _ _),
    fun i e he => (ht _ _ _ (hs i e he)).trans_le (hf _ _),?_⟩⟩
  intro i e d he hd hx hh
  dsimp only at hh
  rw [hx] at hh
  exact hi i _ _ _ (mem_filter.mpr ⟨he,hx⟩) (hs i d hd) hh

namespace Placement

variable (p : Placement σ S l H k) {i : I} {e d : Sym2 V}

def slot (he : e ∈ S i) : Fin (2*k) :=
  ⟨p.index i e,(p.fits _ _ he).trans_le (Nat.sub_le _ _)⟩

def dart (he : e ∈ S i) : Dart I V U J k := vacancy k i (σ.site e) (p.slot he)

lemma distinct (he : e ∈ S i) (hd : d ∈ S i) (hh : p.dart he = p.dart hd) : e = d := by
  simp only [dart,vacancy,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,true_and] at hh
  exact p.inj i e d he hd hh.1 (congrArg Fin.val hh.2)

lemma valid_slot (he : e ∈ S i) : p.slot he ∈ holes l H k i (σ.site e) :=
  mem_filter.mpr ⟨mem_univ _,p.fits _ _ he⟩

end Placement
end LinearArboricity.Sockets
