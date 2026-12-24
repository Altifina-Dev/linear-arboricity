import LinearArboricity.DenseRibs

/-! Pairing of replacement requests. An original arrow is split through
its auxiliary color. The two new arrows are paired with the two arrows
touching its old colors at adjacent corners of the polygon. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

open Polygon

abbrev Arrow (E : Type*) := (E × Bool × Bool) ⊕ Rib E

variable {E C : Type*} {s t : E → C} {A : Finset (Finset E)}

def relevant (A : Finset (Finset E)) : Arrow E → Prop
  | .inl _ => True
  | .inr e => ValidRib A e

noncomputable def arrows [Fintype E] (A : Finset (Finset E)) : Finset (Arrow E) :=
  univ.filter (relevant A)

@[simp] lemma mem_arrows [Fintype E] {a : Arrow E} :
    a ∈ arrows A ↔ relevant A a := by simp [arrows]

namespace CycleForm

variable (D : CycleForm s t)

noncomputable def partnerBit (e : E) (d : Bool) :=
  if D.color e = s e then d else !d

lemma partnerBit_twice (e : E) (d : Bool) :
    D.partnerBit e (D.partnerBit e d) = d := by
  unfold partnerBit
  split <;> simp

def side (e : E) (d : Bool) := if d then D.next e else e

lemma endpoint (hne : ∀ e, s e ≠ t e) (e : E) (d : Bool) :
    D.color (D.side e (D.partnerBit e d)) = if d then t e else s e := by
  rcases D.covers e with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> cases d <;>
    simp [side, partnerBit, hl, hr, (hne e).symm]

noncomputable def Matches (R : Rotor A) : Arrow E → Arrow E → Prop
  | .inl (e, k, d), .inl (e', k', d') =>
      e' = e ∧ k' = !k ∧ d' = D.partnerBit e d
  | .inr e, .inr e' => Partners D.next R e e'
  | _, _ => False

lemma matches_symm {R : Rotor A} {a b : Arrow E} (h : D.Matches R a b) :
    D.Matches R b a := by
  rcases a with ⟨e, k, d⟩ | e <;> rcases b with ⟨e', k', d'⟩ | e' <;>
    simp only [Matches] at h ⊢
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp [partnerBit_twice]
  · exact h.symm

lemma matches_ne {R : Rotor A} {a b : Arrow E} (h : D.Matches R a b) : b ≠ a := by
  intro he
  subst b
  rcases a with ⟨e, k, d⟩ | e
  · have hh : k = !k := h.2.1
    cases k <;> contradiction
  · exact h.1 rfl

variable [Fintype E]

lemma unique_partner (h : Triangulates D.next A) (R : Rotor A)
    {a : Arrow E} (ha : a ∈ arrows A) : ∃! b, b ∈ arrows A ∧ D.Matches R a b := by
  rw [mem_arrows] at ha
  rcases a with ⟨e, k, d⟩ | e
  · refine ⟨.inl (e, !k, D.partnerBit e d), ⟨mem_arrows.mpr trivial, rfl, rfl, rfl⟩, ?_⟩
    rintro (⟨e', k', d'⟩ | e') ⟨_, hh⟩
    · obtain ⟨rfl, rfl, rfl⟩ := hh
      rfl
    · contradiction
  · obtain ⟨e', ⟨he', hh⟩, hu⟩ := h.partner D.moved R (show ValidRib A e from ha)
    refine ⟨.inr e', ⟨mem_arrows.mpr he', hh⟩, ?_⟩
    rintro (⟨f, k, d⟩ | f) ⟨hf, hh'⟩
    · contradiction
    · exact congrArg Sum.inr (hu f ⟨mem_arrows.mp hf, hh'⟩)

theorem pairing (h : Triangulates D.next A) (R : Rotor A) :
    ∃ p, PairsOn (arrows A) p ∧ ∀ a ∈ arrows A, D.Matches R a (p a) := by
  have he (a : Arrow E) : ∃ b, a ∈ arrows A → b ∈ arrows A ∧ D.Matches R a b := by
    by_cases ha : a ∈ arrows A
    · obtain ⟨b, hb, _⟩ := D.unique_partner h R ha
      exact ⟨b, fun _ => hb⟩
    · exact ⟨a, fun h => False.elim (ha h)⟩
  choose p hp using he
  refine ⟨p, fun a ha => ?_, fun a ha => (hp a ha).2⟩
  obtain ⟨hb, hh⟩ := hp a ha
  exact ⟨hb, D.matches_ne hh,
    (D.unique_partner h R hb).unique (hp _ hb) ⟨ha, D.matches_symm hh⟩⟩

end CycleForm

end LinearArboricity.Dense.Template
