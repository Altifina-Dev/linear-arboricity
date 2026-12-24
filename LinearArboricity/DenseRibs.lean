import LinearArboricity.DenseRotor

/-! Pair the remaining requests between two auxiliary colors by the
two occurrences of the corresponding polygon edge. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template.Polygon

abbrev Rib (E : Type*) := Triple E × E

variable {E : Type*} {π : Equiv.Perm E} {A : Finset (Finset E)}
  {t : Finset E} {x y : E} {R : Rotor A} {e : Rib E}

def ValidRib (A : Finset (Finset E)) (e : Rib E) : Prop :=
  match e.1 with
  | .inl x => e.2 = x
  | .inr t => t ∈ A ∧ e.2 ∈ t

def finish (π : Equiv.Perm E) (R : Rotor A) (e : Rib E) : E :=
  match e.1 with
  | .inl x => π.symm x
  | .inr t => R.turn t e.2

def Joins (π : Equiv.Perm E) (R : Rotor A) (e : Rib E) (x y : E) : Prop :=
  (e.2 = x ∧ finish π R e = y) ∨ (e.2 = y ∧ finish π R e = x)

lemma finish_ne (h : ∀ x, π x ≠ x) (R : Rotor A) (he : ValidRib A e) :
    e.2 ≠ finish π R e := by
  obtain ⟨x | t, u⟩ := e
  · change u = x at he
    subst u
    exact fun h' => h x (π.eq_symm_apply.mp h')
  · exact ((R.cyclic t he.1).moves u he.2).symm

lemma joins_support (he : ValidRib A e) (h : Joins π R e x y) :
    e.1 ∈ support π A x y := by
  obtain ⟨u | t, a⟩ := e
  · change a = u at he
    subst a
    apply (support_left _ _ _ _ _).mpr
    change (u = x ∧ π.symm u = y) ∨ (u = y ∧ π.symm u = x) at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact .inr ⟨(π.symm_apply_eq.mp h).symm, rfl⟩
    · exact .inl ⟨(π.symm_apply_eq.mp h).symm, rfl⟩
  · obtain ⟨ht, ha⟩ := he
    have hh := (R.cyclic t ht).inside a ha
    apply (support_right _ _ _ _ _).mpr
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ht, ha, hh⟩
    · exact ⟨ht, hh, ha⟩

lemma support_joins {b : Triple E} (h : x ≠ y) (R : Rotor A)
    (hb : b ∈ support π A x y) :
    ∃! e : Rib E, e.1 = b ∧ ValidRib A e ∧ Joins π R e x y := by
  cases b with
  | inl a =>
    refine ⟨(.inl a, a), ⟨rfl, rfl, ?_⟩, ?_⟩
    · rcases (support_left _ _ _ _ _).mp hb with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact .inr ⟨rfl, π.symm_apply_eq.mpr h.symm⟩
      · exact .inl ⟨rfl, π.symm_apply_eq.mpr h.symm⟩
    · rintro ⟨z, u⟩ ⟨he, hu, _⟩
      change z = Sum.inl a at he
      subst z
      exact Prod.ext rfl hu
  | inr t =>
    obtain ⟨ht, hx, hy⟩ := (support_right _ _ _ _ _).mp hb
    obtain ⟨hor, hnot⟩ := (R.cyclic t ht).sides x hx y hy h
    rcases hor with hxy | hyx
    · refine ⟨(.inr t, x), ⟨rfl, ⟨ht, hx⟩, .inl ⟨rfl, hxy⟩⟩, ?_⟩
      rintro ⟨z, u⟩ ⟨he, _, hh⟩
      change z = Sum.inr t at he
      subst z
      change (u = x ∧ R.turn t u = y) ∨ (u = y ∧ R.turn t u = x) at hh
      rcases hh with ⟨rfl, _⟩ | ⟨rfl, hyx⟩
      · rfl
      · exact False.elim (hnot ⟨hxy, hyx⟩)
    · refine ⟨(.inr t, y), ⟨rfl, ⟨ht, hy⟩, .inr ⟨rfl, hyx⟩⟩, ?_⟩
      rintro ⟨z, u⟩ ⟨he, _, hh⟩
      change z = Sum.inr t at he
      subst z
      change (u = x ∧ R.turn t u = y) ∨ (u = y ∧ R.turn t u = x) at hh
      rcases hh with ⟨rfl, hxy⟩ | ⟨rfl, _⟩
      · exact False.elim (hnot ⟨hxy, hyx⟩)
      · rfl

def Partners (π : Equiv.Perm E) (R : Rotor A) (e f : Rib E) : Prop :=
  e.1 ≠ f.1 ∧ Joins π R f e.2 (finish π R e)

lemma Partners.symm {f : Rib E} (h : Partners π R e f) : Partners π R f e := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact .inl ⟨hx.symm, hy.symm⟩
  · exact .inr ⟨hy.symm, hx.symm⟩

lemma Triangulates.partner (h : Triangulates π A) (hm : ∀ x, π x ≠ x)
    (R : Rotor A) (he : ValidRib A e) :
    ∃! f, ValidRib A f ∧ Partners π R e f := by
  let y := finish π R e
  let S := support π A e.2 y
  have hn : e.2 ≠ y := finish_ne hm R he
  have hh : e.1 ∈ S := joins_support (R := R) he (.inl ⟨rfl, rfl⟩)
  have hc : S.card = 2 := by
    have hp := card_pos.mpr (show S.Nonempty from ⟨_, hh⟩)
    rw [show S = support π A e.2 y from rfl, support_card _ _ hn] at hp ⊢
    exact (h.twice _ _ hn).resolve_left hp.ne'
  obtain ⟨b, hb⟩ := card_eq_one.mp
    (show (S.erase e.1).card = 1 by rw [card_erase_of_mem hh, hc])
  obtain ⟨hb', hbs⟩ := mem_erase.mp (show b ∈ S.erase e.1 by rw [hb]; simp)
  obtain ⟨f, ⟨hf, hfv, hfj⟩, hu⟩ := support_joins hn R hbs
  refine ⟨f, ⟨hfv, ?_, hfj⟩, ?_⟩
  · rw [hf]
    exact hb'.symm
  · rintro a ⟨hav, hn', haj⟩
    have ha : a.1 ∈ S.erase e.1 := mem_erase.mpr ⟨hn'.symm, joins_support hav haj⟩
    rw [hb, mem_singleton] at ha
    exact hu _ ⟨ha, hav, haj⟩

end LinearArboricity.Dense.Template.Polygon
