import LinearArboricity.WaitingLongest

/-! The classes of edges linked by the local pairings are exactly
the maximal real passages. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence

variable {V A : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {π : Continuation V A} {x : V → A} {i j m l : ℕ} {e f : Sym2 V}

def Stable (G : SimpleGraph V) (π : Continuation V A) (x : V → A) (S : Sym2 V → Prop) :=
  ∀ u v w, G.Adj u v → G.Adj v w → π.link v (x v) u w → S s(u,v) → S s(v,w)

def Together (G : SimpleGraph V) (π : Continuation V A) (x : V → A) (e f : Sym2 V) :=
  ∀ S, Stable G π x S → (S e ↔ S f)

lemma stable_hit (hp : P.passage π x) (h1 : P.Stops π x) (h2 : P.reverse.Stops π x) :
    Stable G π x P.hit := by
  intro u v w hu hv h
  rintro ⟨i,hi,he⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases (show i+1 ≤ P.len from hi).eq_or_lt with he|he
    · have ha : G.Adj (P.atV P.len) w := he ▸ hv
      have hh := h1 _ ha
      rw [← he,Nat.add_sub_cancel] at hh
      exact False.elim (hh h)
    · have hh := π.unique _ _ _ _ _ h (hp (i+1) (by omega) he)
      rw [hh]
      exact ⟨i+1,he,rfl⟩
  · by_cases hi' : i = 0
    · subst i
      have ha := h2 w
      change G.Adj (P.atV (P.len-P.len)) w →
        ¬ π.link (P.atV (P.len-P.len)) (x (P.atV (P.len-P.len)))
          (P.atV (P.len-(P.len-1))) w at ha
      rw [Nat.sub_self,show P.len-(P.len-1)=1 by omega] at ha
      exact False.elim (ha hv h)
    · have hh := π.unique _ _ _ _ _ h (π.sym _ _ _ _ (hp i (by omega) hi))
      rw [hh,Sym2.eq_swap]
      refine ⟨i-1,by omega,?_⟩
      rw [edge,show i-1+1=i by omega]
      rfl

lemma visits (hp : P.passage π x) (hi : i < P.len) (S : Sym2 V → Prop)
    (hs : Stable G π x S) : S (P.edge 0) ↔ S (P.edge i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine (ih (by omega)).trans ?_
    have hh := hp (i+1) (by omega) hi
    have hu := P.adj i (by omega)
    have hv := P.adj (i+1) hi
    constructor
    · exact hs _ _ _ hu hv hh
    · unfold edge
      rw [Sym2.eq_swap,Sym2.eq_swap (a := P.atV i)]
      exact hs _ _ _ hv.symm hu.symm (π.sym _ _ _ _ hh)

lemma Longest.class_iff (h : Longest P π x m e) (hc : Clear G π x l m)
    (hb : ∀ R : Sequence G, R.len = m → ¬ R.passage π x) :
    P.hit f ↔ Together G π x e f := by
  constructor
  · rintro ⟨j,hj,rfl⟩ S hs
    obtain ⟨i,hi,rfl⟩ := h.meets
    exact (visits h.fits hi S hs).symm.trans (visits h.fits hj S hs)
  · intro hu
    exact (hu P.hit (stable_hit h.fits (h.stops hc hb) (h.reverse.stops hc hb))).mp h.meets

end LinearArboricity.Terminal.Sequence
