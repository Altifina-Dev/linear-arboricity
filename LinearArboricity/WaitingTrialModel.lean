import LinearArboricity.WaitingTrialExpose

/-! The terminal incidence graph consists of real edges, the tags
and vacancies, and two auxiliary positions at each permitted hub.
All free ends share a single unconstrained vertex. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Signs Splitting Links

variable {V U I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {a : V × Bool}

structure Input (V I U : Type*) where
  place : I → V × Bool
  node : I → Option U
  side : I → Bool

abbrev Point (V U : Type*) := (V × Bool) ⊕ Option U
abbrev Extra (Q : Finset (Option U)) := {u : U // some u ∈ Q} × Bool
abbrev Term (I : Type*) (Q : Finset (Option U)) := I ⊕ Extra Q
abbrev Edge (G : SimpleGraph V) (I : Type*) (Q : Finset (Option U)) :=
  RealEdge G ⊕ Term I Q

noncomputable def site (T : Finset V) (a : V × Bool) :=
  (a.1,if a.1 ∈ T then a.2 else false)

noncomputable def slots (T : Finset V) (a : V × Bool) :=
  if a.1 ∈ T then 2 else if a.2 then 0 else 4

namespace Input

variable (D : Input V I U)

def outlet (Q : Finset (Option U)) : Term I Q → Option U :=
  Sum.elim D.node fun a => some a.1.val

def coeff (Q : Finset (Option U)) : Term I Q → Bool :=
  Sum.elim D.side Prod.snd

noncomputable def loose (T : Finset V) (Q : Finset (Option U)) :
    Term I Q → Point V U :=
  Sum.elim (fun i => .inl (site T (D.place i))) (fun _ => .inr none)

noncomputable def ends (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) : Ends (Edge G I Q) (Point V U)
  | .inl e, b => .inl (slot T p (endsOf G e b) (endsOf G e (!b)))
  | .inr i, b => if b then .inr (D.outlet Q i) else D.loose T Q i

def signs (G : SimpleGraph V) (Q : Finset (Option U)) : Ends (Edge G I Q) Bool
  | .inl _, _ => true
  | .inr i, b => if b then D.coeff Q i else true

noncomputable def used (T : Finset V) (a : V × Bool) :=
  univ.filter fun i => site T (D.place i) = a

def Full (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool) :=
  ∀ a, (usedAt G T p a).card + (D.used T a).card = slots T a

def Equal (Q : Finset (Option U)) :=
  ∀ u, ∑ i ∈ atHub (D.outlet Q) u, value (D.coeff Q i) = 0

lemma degree_slot (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) (a : V × Bool) :
    degree (D.ends G T p Q) univ (.inl a) = (usedAt G T p a).card + (D.used T a).card := by
  let f v u := (slot T p v u).2
  have he : degree (bins (endsOf G) (kind G f)) univ a = (usedAt G T p a).card := by
    rcases a with ⟨v,b⟩
    rw [degree_kind]
    simp [usedAt,f,slot]
  rw [← he,used,card_filter]
  unfold Signs.degree
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [inc,ends,loose,f,bins,kind,slot]

lemma degree_hub (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) (u : U) :
    degree (D.ends G T p Q) univ (.inr (some u)) = (atHub (D.outlet Q) u).card := by
  rw [Signs.degree,Fintype.sum_sum_type,atHub,card_filter]
  have hh (i : Term I Q) : D.loose T Q i ≠ .inr (some u) := by
    cases i <;> simp [loose]
  simp [inc,ends,hh]

lemma hub_sum (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (Q : Finset (Option U)) (u : U) (x : Edge G I Q → Bool) :
    ∑ e, contribution (D.ends G T p Q) (D.signs G Q) (.inr (some u)) e (x e) =
      ∑ i ∈ atHub (D.outlet Q) u, value (D.coeff Q i)*value (x (.inr i)) := by
  rw [Fintype.sum_sum_type,atHub,sum_filter]
  have hh (i : Term I Q) : D.loose T Q i ≠ .inr (some u) := by
    cases i <;> simp [loose]
  simp [contribution,ends,signs,hh]

lemma Equal.even {D : Input V I U} (h : D.Equal Q)
    (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool) (u : U) :
    2 ∣ degree (D.ends G T p Q) univ (.inr (some u)) := by
  apply even_hub (c := D.signs G Q) (s := fun _ => true)
  rw [hub_sum]
  simpa [value] using h u

end Input
end LinearArboricity.Terminal.Project
