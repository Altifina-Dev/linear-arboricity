import LinearArboricity.WaitingTrialKeep

/-! Express both deletions on the individual groups. The local ball
bound for the first transfer preserves enough clean edges in every
window of the second. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Free Free.Slots Links

variable {V J W : Type*} [Fintype V] [Fintype J] {L : J → SimpleGraph V}
    {d K k l m : ℕ} {S : Finset (Sym2 V)} {i j : J} {x y : V}
    {G H M : SimpleGraph V} {B : Finset ↥S} {Y : Finset V}
    {F F' : SimpleGraph W} {T T' : Finset W}

omit [Fintype V] [Fintype J] in
lemma sparse_sub (h : Sparse F T l) (hf : F' ≤ F) (ht : T' ⊆ T) :
    Sparse F' T' l := by
  intro P hp
  let Q : Sequence F := ⟨P.len,P.atV,fun i hi => hf (P.adj i hi),P.simple⟩
  exact le_trans (card_le_card (inter_subset_inter (Subset.refl _) ht)) (h Q hp)

omit [Fintype J] in
lemma after_sheets (he : Transfer.Eligible G M S d) (L : J → SimpleGraph V) (B : Finset ↥S) :
    after (sheets L) (Sym2.map Prod.snd) B = sheets (fun j => L j \ moved B) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hh : i = j
  · subst j
    change (slice (after (sheets L) (Sym2.map Prod.snd) B) i).Adj x y ↔
      i = i ∧ (L i \ moved B).Adj x y
    rw [slice_after he,and_iff_right rfl]
  · exact iff_of_false (fun h => hh (after_le _ _ _ h).1) (fun h => hh h.1)

lemma windows_second (he : Transfer.Eligible G M S d) (hs : ∀ j, L j ≤ G)
    (hw : ∀ j, Windows (L j) S l 5) (hl : 1000 ≤ l)
    (hb : Separation.Recent G Y 1) (B : Finset ↥S) :
    Windows (after (sheets L) (Sym2.map Prod.snd) B)
      (eligible (after (sheets L) (Sym2.map Prod.snd) B)
        (Sym2.map Prod.snd) (survives S Y)) l 10 := by
  rw [after_sheets he]
  exact windows fun j => ((hw j).subset sdiff_le).after (sdiff_le.trans (hs j)) hl hb

end LinearArboricity.Terminal.Project
