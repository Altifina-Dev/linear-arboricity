import LinearArboricity.WaitingRawIdentity

/-! Apply the second transfer to all length-m passages. The overlap
bound is derived from continuation uniqueness. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence
open Transfer Directions

variable {V A : Type*} {G H : SimpleGraph V} {P Q : Sequence G}
    {π : Continuation V A} {x : V → A} {m l d K : ℕ} {e : Sym2 V}
    {S : Finset (Sym2 V)}

noncomputable def eligibleEnds (S : Finset (Sym2 V)) (P : Sequence G) :=
  univ.filter fun e : ↥S => P.hit e.val

lemma eligible_upper (S : Finset (Sym2 V)) (P : Sequence G) :
    (eligibleEnds S P).card ≤ P.len := by
  refine le_trans (card_le_card_of_injOn Subtype.val
    (t := (range P.len).image P.edge) ?_ Subtype.val_injective.injOn)
    (card_image_le.trans (card_range _).le)
  intro e he
  obtain ⟨i,hi,h⟩ := (mem_filter.mp he).2
  exact mem_image.mpr ⟨i,mem_range.mpr hi,h⟩

lemma trail_tests [Fintype V] (hu : (m:ℝ) ≤ scale d ^ 12) (hk : 2*m ≤ d^K)
    (hl : ∀ P : Sequence G, P.len = m → P.passage π x →
      scale d ^ 12 / 20 ≤ (eligibleEnds S P).card) :
    Trails (fun i : Codes m (long (G := G) π x m) => eligibleEnds S (rep i)) K d := by
  refine ⟨fun i => hl _ (rep_bad i).1 (rep_bad i).2,?_,?_⟩
  · intro i
    exact (Nat.cast_le.mpr ((eligible_upper S (rep i)).trans_eq (rep_bad i).1)).trans hu
  · intro e
    refine le_trans (card_le_card ?_) ((overlap (G := G) π x m e.val).trans hk)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hi).2).2⟩

def promote (h : H ≤ G) (Q : Sequence H) : Sequence G :=
  ⟨Q.len,Q.atV,fun i hi => h (Q.adj i hi),Q.simple⟩

lemma Clear.restrict (h : Clear G π x l m) (hs : H ≤ G) : Clear H π x l m := by
  refine ⟨?_,h.proper,?_⟩
  · intro v p hp
    have hh := h.girth v _ (hp.mapLe hs)
    rwa [← Walk.length_edges,sub_edges,Walk.length_edges] at hh
  · intro Q hQ
    obtain ⟨hl,hu,p,hp⟩ := hQ
    exact h.avoids (promote hs Q) ⟨hl,hu,p.mapLe hs,by
      rwa [← Walk.length_edges,sub_edges,Walk.length_edges]⟩

lemma removed (hs : H ≤ G) (B : Finset ↥S)
    (ho : ∀ e ∈ B, e.val ∉ H.edgeSet)
    (hb : ∀ i : Codes m (long (G := G) π x m), ∃ e ∈ B, e ∈ eligibleEnds S (rep i)) :
    ∀ Q : Sequence H, Q.len = m → ¬ Q.passage π x := by
  intro Q hQ hq
  let P := promote hs Q
  have hp : long π x m P := ⟨hQ,hq⟩
  let i : Codes m (long (G := G) π x m) := ⟨encode m P,P,hp,rfl⟩
  obtain ⟨e,he,h⟩ := hb i
  obtain ⟨k,hk,hk'⟩ := (mem_filter.mp h).2
  obtain ⟨hn,ht⟩ := encode_injective (rep_bad i).1.le hp.1.le (rep_encode i)
  apply ho e he
  rw [← hk',Trace.Board.edge_agree ht hk]
  exact Q.adj k (hk.trans_eq hn)

end LinearArboricity.Terminal.Sequence
