import LinearArboricity.WaitingReserveQuota
import LinearArboricity.PrimeHalveDecision

/-! The incidence graph between the final cost and cost two.
All free ends in one group share a single unconstrained vertex.
This preserves separation between groups and bounds the number
of free tags in each simple signed circuit. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Project.Level
open Signs Splitting Links Fragments

universe u

variable {V I J W : Type u} [Fintype V] [Fintype I] [Fintype W] [Fintype J]
    {D : Input (W × V) I (J × W)} {L : W → SimpleGraph V} {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {c k d : ℕ}

abbrev Node (V J W : Type u) := ((W × V) × Bool) ⊕ ((J × W) ⊕ W)

def group : Node V J W → W := Sum.elim (fun a => a.1.1) (Sum.elim Prod.snd id)

def hub : Node V J W → Option (Option J) :=
  Sum.elim (fun _ => none) (Sum.elim (fun z => some (some z.1)) (fun _ => some none))

def free (v : Node V J W) := hub v = some none

section Data

variable (D L T p c)

noncomputable def holes (a : (W × V) × Bool) :=
  quota T c a - ((usedAt (sheets L) T p a).card + (D.used T a).card)

abbrev Inputs := RealEdge (sheets L) ⊕ (I ⊕ (Σ a, Fin (holes D L T p c a)))

def label : I ↪ Inputs D L T p c :=
  ⟨fun i => .inr (.inl i),fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩

def outlet (i : I) : (J × W) ⊕ W :=
  match D.node i with
  | none => .inr (D.place i).1.1
  | some u => .inl u

noncomputable def ends : Ends (Inputs D L T p c) (Node V J W)
  | .inl e, b => .inl (slot T p (endsOf (sheets L) e b) (endsOf (sheets L) e (!b)))
  | .inr (.inl i), b => if b then .inr (outlet D i) else .inl (site T (D.place i))
  | .inr (.inr a), b => if b then .inr (.inr a.1.1.1) else .inl a.1

def polarity : Ends (Inputs D L T p c) Bool
  | .inl _, _ => true
  | .inr (.inl i), b => if b then D.side i else true
  | .inr (.inr _), _ => true

omit [Fintype W] [Fintype J] [Fintype V] [Fintype I] in
lemma outlet_iff (i : I) (u : J × W) : outlet D i = .inl u ↔ D.node i = some u := by
  cases h : D.node i <;> simp [outlet,h]

end Data

omit [Fintype J] in
lemma group_eq (h : ∀ i u, D.node i = some u → u.2 = (D.place i).1.1)
    (e : Inputs D L T p c) :
    group (ends D L T p c e false) = group (ends D L T p c e true) := by
  rcases e with e|i|a
  · exact (ends_adj e false).1
  · cases hh : D.node i with
    | none => simp [ends,outlet,hh,group,site]
    | some u => simpa [ends,outlet,hh,group,site] using (h i u hh).symm
  · rfl

omit [Fintype J] in
lemma at_slot (h : Within D (sheets L) T p c) (a : (W × V) × Bool) :
    Signs.degree (ends D L T p c) univ (.inl a) = quota T c a := by
  let f v u := (slot T p v u).2
  have he : Signs.degree (bins (endsOf (sheets L)) (kind (sheets L) f)) univ a =
      (usedAt (sheets L) T p a).card := by
    rcases a with ⟨v,b⟩
    rw [degree_kind]
    apply congrArg Finset.card
    ext y
    simp only [usedAt,mem_filter]
    exact and_congr_right fun _ => ⟨fun hu => Prod.ext rfl hu,fun hu => congrArg Prod.snd hu⟩
  have hu := Nat.add_sub_of_le (h a)
  change _ + holes D L T p c a = _ at hu
  rw [← hu,← he,Input.used,card_filter]
  unfold Signs.degree
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp [inc,ends,bins,kind,f,slot,add_assoc]
  rw [card_filter]
  congr!

omit [Fintype J] in
lemma at_hub (u : J × W) (x : Inputs D L T p c → Bool) :
    ∑ e, contribution (ends D L T p c) (polarity D L T p c) (.inr (.inl u)) e (x e) =
      ∑ i ∈ atHub D.node u, value (D.side i) * value (x (label D L T p c i)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,atHub,sum_filter]
  simp [contribution,ends,polarity,outlet_iff,label]

end LinearArboricity.Terminal.Project.Level
