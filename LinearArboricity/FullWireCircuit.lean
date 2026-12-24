import LinearArboricity.CutTransferPhysical

/-! A connected component of the multigraph of expanders corresponds
to exactly one circuit of ports. The outside pairing is one edge per
sequence of paths, with loops and parallel edges allowed. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.FullWire

open Cut.Join Cut.Draw

variable {U I : Type*} {p q : U → U} {c : U → I} {b : U → Bool} {x y : U}

/-- Paths in the multigraph of expanders. Each port gives one
orientation of the edge to its outside partner. -/
def Connected (p : U → U) (c : U → I) (i j : I) :=
  Relation.ReflTransGen (fun u v => ∃ a, c a = u ∧ c (p a) = v) i j

/-- Two ports on one circuit of the two matchings. -/
def OnCircuit (p q : U → U) (x y : U) :=
  Relation.ReflTransGen (fun u v => p u = v ∨ q u = v) x y

lemma from_linked (hp : Pairing p) (hq : Pairing q) (hl : Linked p q x y) :
    OnCircuit p q x y := by
  let f (z) := decide (OnCircuit p q x z)
  have he (r : U → U) (hr : Pairing r) (ha : r = p ∨ r = q) : Stable r f := by
    have hh (a) : OnCircuit p q x a → OnCircuit p q x (r a) := by
      intro h
      exact Relation.ReflTransGen.tail h (by rcases ha with rfl|rfl; exact .inl rfl; exact .inr rfl)
    intro a
    exact decide_eq_decide.mpr ⟨hh a,fun h => by simpa only [hr.inverse a] using hh _ h⟩
  exact (decide_eq_decide.mp (hl f (he p hp (.inl rfl)) (he q hq (.inr rfl)))).mp .refl

lemma one_circuit (hp : Pairing p) (hq : Abstract q c b)
    (h : ∀ a d, c a = c d → Linked p q a d) (x y : U) :
    OnCircuit p q x y ↔ Connected p c (c x) (c y) := by
  constructor
  · intro hs
    unfold OnCircuit at hs
    induction hs with
    | refl => exact .refl
    | @tail a d _ had ih =>
      rcases had with rfl|rfl
      · exact Relation.ReflTransGen.tail ih ⟨a,rfl,rfl⟩
      rwa [hq.color]
  · have hh (j : I) (hj : Connected p c (c x) j) : ∀ a, c a = j → OnCircuit p q x a := by
      unfold Connected at hj
      induction hj with
      | refl => exact fun a ha => from_linked hp hq.toPairing (h _ _ ha.symm)
      | @tail i j _ hij ih =>
        obtain ⟨u,hu,hv⟩ := hij
        intro a ha
        have hn : OnCircuit p q x (p u) := Relation.ReflTransGen.tail (ih u hu) (.inl rfl)
        exact Relation.ReflTransGen.trans hn (from_linked hp hq.toPairing (h _ _ (hv.trans ha.symm)))
    exact fun h => hh _ h y rfl

variable {C V : Type*} [Fintype V] [Fintype C] {D : C → Type*} [∀ j, Fintype (D j)]
    {F : I → SimpleGraph V} {σ τ : ∀ j, D j → D j}
    {L : ∀ j, D j → I} {B : ∀ j, D j → Bool} {s : ∀ j, D j → V}

omit [Fintype V] [Fintype C] [∀ j, Fintype (D j)] in
lemma color_unique (r : Replacement σ τ L B s F) (j k : C) (x : D j) (y : D k)
    (he : s(s j x,s j (τ j x)) = s(s k y,s k (τ k y))) : j = k := by
  rcases Sym2.eq_iff.mp he with ⟨h,h'⟩|⟨h,h'⟩
  · exact congrArg Sigma.fst (r.unique j x k y h h')
  have hh : s j (τ j x) = s k (τ k (τ k y)) := by rwa [(r.pair k).inverse]
  exact congrArg Sigma.fst (r.unique j x k (τ k y) h hh)

end LinearArboricity.FullWire
