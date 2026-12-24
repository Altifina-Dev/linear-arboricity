import LinearArboricity.WaitingPositions

/-! Each real position and each tag has a pair index and an original
sign. The pair index determines the raw edge, also in pairs containing
two non-real positions. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free.Slots
open Sequence Links Trace

variable {V A I : Type*} {G : SimpleGraph V} {s : Sym2 V → Bool}
    {v u w : V} {S : Slots G s} {y : V → Bool}

abbrev Seat (V A : Type*) := (V × Bool) ⊕ A
abbrev Piece (V A : Type*) := Sym2 V ⊕ Seat V A
abbrev Position (V A : Type*) := Seat V A × Bool

variable (S y)

def seat (A : Type*) (v u : V) : Seat V A := .inl (v,S.part v (y v) u)

def realPos (A : Type*) (v u : V) : Position V A :=
  (S.seat y A v u,s s(v,u))

def covers (a : Seat V A) (e : Sym2 V) :=
  ∃ v u, G.Adj v u ∧ S.seat y A v u = a ∧ s(v,u) = e

noncomputable def piece (A : Type*) (e : Sym2 V) : Piece V A :=
  .inl (rawId G (S.rule le_rfl) y e)

noncomputable def key (a : Seat V A) : Piece V A :=
  if h : ∃ e, S.covers y a e then S.piece y A h.choose else .inr a

variable {S y} {a : Seat V A} {e f : Sym2 V}

lemma same_piece (hu : G.Adj v u) (hw : G.Adj v w)
    (he : S.part v (y v) u = S.part v (y v) w) :
    S.piece y A s(v,u) = S.piece y A s(v,w) := by
  by_cases hh : s s(v,u) = s s(v,w)
  · rw [S.single hu hw he hh]
  · have h := one_id (π := S.rule le_rfl) (x := y) hu.symm hw ⟨hu,hw,hh,he⟩
    rw [Sym2.eq_swap (a := u)] at h
    exact congrArg Sum.inl h

lemma determines (he : S.covers y a e) (hf : S.covers y a f) :
    S.piece y A e = S.piece y A f := by
  obtain ⟨v,u,hu,rfl,rfl⟩ := he
  obtain ⟨v',w,hw,h,rfl⟩ := hf
  obtain ⟨rfl,h⟩ := Prod.mk.inj (Sum.inl.inj h)
  exact same_piece hu hw h.symm

lemma key_real (S : Slots G s) (y : V → Bool) (A : Type*) (h : G.Adj v u) :
    S.key y (S.seat y A v u) = S.piece y A s(v,u) := by
  have he : S.covers y (S.seat y A v u) s(v,u) := ⟨v,u,h,rfl,rfl⟩
  have hh : ∃ e, S.covers y (S.seat y A v u) e := ⟨_,he⟩
  rw [key,dif_pos hh]
  exact determines hh.choose_spec he

lemma key_left (h : S.key y a = .inl e) :
    ∃ v u, G.Adj v u ∧ S.seat y A v u = a ∧ rawId G (S.rule le_rfl) y s(v,u) = e := by
  rw [key] at h
  split at h
  · next hh =>
    obtain ⟨v,u,hu,ha,he⟩ := hh.choose_spec
    exact ⟨v,u,hu,ha,by rw [he]; exact Sum.inl.inj h⟩
  · contradiction

lemma key_right {b : Seat V A} (h : S.key y a = .inr b) : a = b := by
  rw [key] at h
  split at h
  · exact False.elim (Sum.noConfusion h)
  · exact Sum.inr.inj h

def MateFree (S : Slots G s) (y : V → Bool) (a : Position V A) :=
  ∀ v u, G.Adj v u → S.realPos y A v u ≠ a

lemma opposite {p : Position V A} (hh : S.MateFree y p) (hu : G.Adj v u)
    (he : S.seat y A v u = p.1) : p = (S.seat y A v u,!s s(v,u)) := by
  have hn : s s(v,u) ≠ p.2 := fun h => hh v u hu (Prod.ext he h)
  exact Prod.ext he.symm ((show ∀ a b : Bool, a ≠ b → b = !a by decide) _ _ hn)

end LinearArboricity.Terminal.Free.Slots
