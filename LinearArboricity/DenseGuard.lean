import LinearArboricity.DenseSequence

/-! Local availability for rules R1 and R2, v44 §5.3. We account for
all three partners tested in one fixed color and both cross entries. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {n : ℕ}

def firstPartner (c a : Label n) : Cell n := (c, rho c a)
def lastPartner (c a : Label n) : Cell n := (c, lastRow c a)

lemma partner_ne (c a : Label n) : rho c a ≠ lastRow c a := by
  intro h
  have he : tour c a = a := by rw [tour, h, lastRow_lastRow]
  have hh := tour_flip c a
  rw [he] at hh
  cases a.1 <;> simp_all

lemma rho_inj (c : Label n) : Function.Injective (rho c) :=
  Function.Involutive.injective (rho_rho c)

lemma lastRow_inj (c : Label n) : Function.Injective (lastRow c) :=
  Function.Involutive.injective (lastRow_lastRow c)

lemma row_color (a b : Label n) : row (color a b) b = a := by
  apply column_injective (color a b)
  rw [column_row, column_color]

lemma color_left (b : Label n) : Function.Injective (fun a => color a b) := by
  intro a a' h
  simpa only [row_color] using congrArg (fun c => row c b) h

lemma color_right (a : Label n) : Function.Injective (color a) := by
  intro b b' h
  simpa only [column_color] using congrArg (fun c => column c a) h

def crossFirst (c a z : Label n) : Label n := color a (column c z)
def crossLast (c a z : Label n) : Label n := color z (column c a)

lemma crossFirst_inj (c a : Label n) : Function.Injective (crossFirst c a) :=
  (color_right a).comp (column_injective c)

lemma crossLast_inj (c a : Label n) : Function.Injective (crossLast c a) :=
  color_left _

lemma crossFirst_cell (c a z : Label n) :
    entry (some false, a) (crossFirst c a z) = (crossFirst c a z, a) := rfl

lemma crossLast_cell (c a z : Label n) :
    entry (some true, column c a) (crossLast c a z) = (crossLast c a z, z) := by
  exact Prod.ext rfl (row_color z (column c a))

variable [NeZero n] {P : Finset (Cell n)} {t u w : ℕ}

structure Capacity (P : Finset (Cell n)) (t u w : ℕ) : Prop where
  positive : 0 < t
  total : P.card ≤ u * t
  per_line : ∀ l, (slice P l).card ≤ w

noncomputable def forbiddenAlong (P : Finset (Cell n)) (t : ℕ) (l : Line n)
    (f : Label n → Label n) : Finset (Label n) := univ.filter fun z => f z ∈ denied P t l

lemma Capacity.along (h : Capacity P t u w) (l : Line n) {f : Label n → Label n}
    (hi : Function.Injective f) : (forbiddenAlong P t l f).card ≤ w + 2 * u := by
  refine le_trans ?_ ((denied_card h.positive h.total l).trans (Nat.add_le_add_right
    (h.per_line l) _))
  exact card_le_card_of_injOn _ (fun _ hz => (mem_filter.mp hz).2) hi.injOn

noncomputable def avoidThree (P : Finset (Cell n)) (t : ℕ) (c : Label n) :=
  denied P t (none, c) ∪ forbiddenAlong P t (none, c) (rho c) ∪
    forbiddenAlong P t (none, c) (lastRow c)

noncomputable def avoidSwitch (P : Finset (Cell n)) (t : ℕ) (c a : Label n) :=
  avoidThree P t c ∪ forbiddenAlong P t (some false, a) (crossFirst c a) ∪
    forbiddenAlong P t (some true, column c a) (crossLast c a)

lemma Capacity.three (h : Capacity P t u w) (c : Label n) :
    (avoidThree P t c).card ≤ 3 * (w + 2 * u) := by
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _)
    (h.along _ (lastRow_inj c))).trans ?_)
  have ha := (denied_card h.positive h.total (none, c)).trans
    (Nat.add_le_add_right (h.per_line _) _)
  have hb := h.along (none, c) (rho_inj c)
  omega

lemma Capacity.switch (h : Capacity P t u w) (c a : Label n) :
    (avoidSwitch P t c a).card ≤ 5 * (w + 2 * u) := by
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _)
    (h.along _ (crossLast_inj c a))).trans ?_)
  have ha := h.three c
  have hb := h.along (some false, a) (crossFirst_inj c a)
  omega

lemma three_allowed {c z : Label n} (h : z ∉ avoidThree P t c) :
    z ∉ denied P t (none, c) ∧ rho c z ∉ denied P t (none, c) ∧
      lastRow c z ∉ denied P t (none, c) := by
  simpa only [avoidThree, forbiddenAlong, mem_union, mem_filter, mem_univ, true_and,
    not_or, and_assoc] using h

lemma switch_allowed {c a z : Label n} (h : z ∉ avoidSwitch P t c a) :
    z ∉ avoidThree P t c ∧ crossFirst c a z ∉ denied P t (some false, a) ∧
      crossLast c a z ∉ denied P t (some true, column c a) := by
  simpa only [avoidSwitch, forbiddenAlong, mem_union, mem_filter, mem_univ, true_and,
    not_or, and_assoc] using h

end LinearArboricity.Dense.Template
