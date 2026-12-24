import LinearArboricity.WaitingSlots

/-! A group without tags needs no links at hubs. Give every raw edge
one sign and reverse all its colours together. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free.Slots
open LocalLemma Sampling Sequence Trace

variable {V : Type*} {G H : SimpleGraph V} {s : Sym2 V → Bool}
    {v u w z : V} {S : Slots G s} {hs : H ≤ G} {y : V → Bool}

def need (s : Sym2 V → Bool) (c : Bool) (e : Sym2 V) := s e == c

lemma different (h : (S.rule hs).link v (y v) u w)
    (x : Sym2 V → Bool) (c : Bool)
    (hx : x (rawId H (S.rule hs) y s(u,v)) = need s c s(u,v)) :
    x (rawId H (S.rule hs) y s(v,w)) ≠ need s c s(v,w) := by
  rw [← one_id (π := S.rule hs) (x := y) h.1.symm h.2.1 h,hx,Sym2.eq_swap (a := u)]
  have he : ∀ a b c : Bool, a ≠ b → (a == c) ≠ (b == c) := by decide
  exact he _ _ _ h.2.2.1

lemma next (hu : H.Adj v u) (hw : H.Adj v w)
    (x : Sym2 V → Bool) (c : Bool)
    (hx : x (rawId H (S.rule hs) y s(v,u)) = need s c s(v,u))
    (hx' : x (rawId H (S.rule hs) y s(v,w)) = need s c s(v,w))
    (he : S.part v (y v) u = S.part v (y v) w) : u = w := by
  by_cases hh : s s(v,u) = s s(v,w)
  · exact S.single (hs hu) (hs hw) he hh
  · rw [Sym2.eq_swap (a := v)] at hx
    exact False.elim (different (S := S) (hs := hs) (y := y) ⟨hu,hw,hh,he⟩ x c hx hx')

noncomputable def board (S : Slots G s) (hs : H ≤ G) (y : V → Bool) : Board H (Sym2 V) where
  sign := rawId H (S.rule hs) y
  need := need s
  next := by
    intro x c u v w z hu hw hz hwu hzu hx hw' hz'
    rw [Sym2.eq_swap (a := u)] at hx
    have hh := next (S := S) (hs := hs) (y := y) hu.symm hw x c hx hw'
    have hh' := next (S := S) (hs := hs) (y := y) hu.symm hz x c hx hz'
    have hb : ∀ a b d : Bool, a ≠ b → a ≠ d → b = d := by decide
    exact next (S := S) (hs := hs) (y := y) hw hz x c hw' hz'
      (hb _ _ _ (mt hh hwu.symm) (mt hh' hzu.symm))

lemma bound [Fintype V] (S : Slots G s) (hs : H ≤ G) (x : Sym2 V → Bool)
    (y : V → Bool) (c : Bool) (v : V) :
    ((S.board hs y).graph x c).degree v ≤ 2 := by
  rw [← card_neighborFinset_eq_degree]
  refine le_trans (card_le_card_of_injOn (S.part v (y v)) (t := univ)
    (fun _ _ => mem_univ _) ?_) (by simp)
  intro u hu w hw
  obtain ⟨hu,hx⟩ := (mem_neighborFinset _ _ _).mp hu
  obtain ⟨hw,hx'⟩ := (mem_neighborFinset _ _ _).mp hw
  exact next (S := S) (hs := hs) (y := y) hu hw x c hx hx'

lemma partitions (S : Slots G s) (hs : H ≤ G) (x : Sym2 V → Bool) (y : V → Bool) :
    (S.board hs y).graph x false ⊔ (S.board hs y).graph x true = H ∧
      Disjoint ((S.board hs y).graph x false) ((S.board hs y).graph x true) := by
  constructor
  · ext u v
    change (H.Adj u v ∧ x (rawId H (S.rule hs) y s(u,v)) = need s false s(u,v)) ∨
      (H.Adj u v ∧ x (rawId H (S.rule hs) y s(u,v)) = need s true s(u,v)) ↔ H.Adj u v
    unfold need
    cases s s(u,v) <;> cases x (rawId H (S.rule hs) y s(u,v)) <;> simp
  · apply disjoint_iff.mpr
    ext u v
    change (H.Adj u v ∧ x (rawId H (S.rule hs) y s(u,v)) = need s false s(u,v)) ∧
      (H.Adj u v ∧ x (rawId H (S.rule hs) y s(u,v)) = need s true s(u,v)) ↔ False
    unfold need
    cases s s(u,v) <;> cases x (rawId H (S.rule hs) y s(u,v)) <;> simp

end LinearArboricity.Terminal.Free.Slots
