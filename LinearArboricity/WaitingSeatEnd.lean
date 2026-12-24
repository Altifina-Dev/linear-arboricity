import LinearArboricity.WaitingSeat

/-! A real passage has at most two available positions, one at
each end. A raw edge with no real positions has two by definition. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free.Slots
open Sequence Links Trace

variable {V A I : Type*} {G : SimpleGraph V} {s : Sym2 V → Bool}
    {v u w : V} {S : Slots G s} {y : V → Bool} {p : Position V A}
    {Q : Sequence G} {m l : ℕ}

lemma no_next (hh : S.MateFree y p) (hu : G.Adj v u) (he : S.seat y A v u = p.1)
    (h : (S.rule le_rfl).link v (y v) u w) : False := by
  obtain ⟨_,hw,hn,hs⟩ := h
  apply hh v w hw
  rw [opposite hh hu he]
  exact Prod.ext (by simp [seat,realPos,hs])
    ((show ∀ a b : Bool, a ≠ b → b = !a by decide) _ _ hn)

def endPos (S : Slots G s) (y : V → Bool) (A : Type*) (v u : V) : Position V A :=
  (S.seat y A v u,!s s(v,u))

noncomputable def openEnds (S : Slots G s) (y : V → Bool) (A : Type*) (Q : Sequence G) :=
  ({S.endPos y A (Q.atV 0) (Q.atV 1),S.endPos y A (Q.atV Q.len) (Q.atV (Q.len-1))}
    : Finset (Position V A))

lemma at_end (hh : S.MateFree y p) (hu : G.Adj v u) (he : S.seat y A v u = p.1)
    (hq : Q.passage (S.rule le_rfl) y) (hf : Q.hit s(v,u)) :
    p ∈ S.openEnds y A Q := by
  obtain ⟨i,hi,hi'⟩ := hf
  rcases Sym2.eq_iff.mp hi' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases hi0 : i = 0
    · subst i
      rw [opposite hh hu he]
      exact mem_insert_self _ _
    · have h := (S.rule le_rfl).sym _ _ _ _ (hq i (by omega) hi)
      exact False.elim (no_next hh hu he h)
  · by_cases hi0 : i+1 = Q.len
    · have h := opposite hh hu he
      rw [hi0,show i=Q.len-1 by omega] at h
      rw [h]
      exact mem_insert_of_mem (mem_singleton_self _)
    · exact False.elim (no_next hh hu he (hq (i+1) (by omega) (by omega)))

variable [Fintype I] {pos : I → Position V A}

lemma key_card (R : Raw (S.board le_rfl y) (Sym2 V) Bool l m)
    (hr : R.id = rawId G (S.rule le_rfl) y)
    (hp : R.rule = S.rule le_rfl) (hy : R.choice = y)
    (hi : Function.Injective pos) (hf : ∀ i, S.MateFree y (pos i)) (e : Piece V A) :
    (univ.filter fun i => S.key y (pos i).1 = e).card ≤ 2 := by
  cases e with
  | inl e =>
    refine le_trans (card_le_card_of_injOn pos (t := S.openEnds y A (R.route e))
      ?_ hi.injOn) card_le_two
    intro i hi
    obtain ⟨v,u,hu,he,ht⟩ := key_left (mem_filter.mp hi).2
    have hh := R.holds s(v,u) hu
    rw [hr,ht] at hh
    have hq := R.fits e
    rw [hp,hy] at hq
    exact at_end (hf i) hu he hq hh
  | inr e =>
    refine le_trans (card_le_card_of_injOn (fun i => (pos i).2) (t := univ)
      (fun _ _ => mem_univ _) ?_) (by simp)
    exact fun i hi' j hj' h => hi (Prod.ext ((key_right (mem_filter.mp hi').2).trans
      (key_right (mem_filter.mp hj').2).symm) h)

end LinearArboricity.Terminal.Free.Slots
