import LinearArboricity.DenseExchange
import Mathlib.Tactic.LinearCombination

/-! The 3m lines of a batch, indexed by a fixed color, row or column.
On each half of a line, the opposite end of the end matching varies
injectively, and there is at most one fixed point at each end. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

abbrev Line (n : ℕ) := Option Bool × Label n

variable {n : ℕ}

def shade (l : Line n) (a : Label n) : Label n := if l.1 = none then l.2 else a

def axis (d : Bool) (l : Line n) (a : Label n) : Label n :=
  match l.1, d with
  | none, false => a
  | none, true => column l.2 a
  | some false, false => l.2
  | some false, true => column a l.2
  | some true, false => row a l.2
  | some true, true => l.2

def across (d : Bool) (c x : Label n) : Label n :=
  if d then sigma c x else rho c x

def mate (d : Bool) (l : Line n) (a : Label n) : Label n :=
  across d (shade l a) (axis d l a)

lemma axis_column (l : Line n) (a : Label n) :
    column (shade l a) (axis false l a) = axis true l a := by
  rcases l with ⟨_ | (_ | _), b⟩ <;> simp [shade, axis]

lemma axis_color (l : Line n) (a : Label n) :
    color (axis false l a) (axis true l a) = shade l a := by
  rw [← axis_column, color_column]

lemma axis_inj (d : Bool) (l : Line n) (h : l.1 ≠ some d) : Function.Injective (axis d l) := by
  rcases l with ⟨_ | (_ | _), b⟩ <;> cases d <;> simp at h ⊢
  · exact Function.injective_id
  · exact column_injective b
  · intro x y he
    simpa [axis] using congrArg (color b) he
  · intro x y he
    have hh := congrArg (fun z => color z b) he
    have hf (a : Label n) : color (row a b) b = a := by
      simpa only [column_row] using color_column a (row a b)
    simpa only [axis, hf] using hh

lemma axis_const (d : Bool) (l : Line n) (h : l.1 = some d) (a : Label n) :
    axis d l a = l.2 := by
  rcases l with ⟨u, b⟩
  change u = some d at h
  subst u
  cases d <;> rfl

lemma across_inj (d : Bool) (c : Label n) : Function.Injective (across d c) := by
  have h : Function.LeftInverse (across d c) (across d c) := by
    intro x
    cases d <;> simp [across]
  exact h.injective

lemma mate_color_inj (d : Bool) (c : Label n) :
    Function.Injective (mate d (none, c)) :=
  (across_inj d c).comp (axis_inj d (none, c) (by simp))

lemma unit_five (h : Nat.Coprime n 30) : IsUnit (5 : ZMod n) := by
  have hh : Nat.Coprime 5 n := h.symm.of_dvd_left (by decide)
  simpa using (ZMod.isUnit_iff_coprime 5 n).mpr hh

lemma unit_four (h : Nat.Coprime n 30) : IsUnit (4 : ZMod n) := by
  have he : (4 : ZMod n) = 2 * 2 := by norm_num
  rw [he]
  exact (unit_two h).mul (unit_two h)

lemma mate_half_inj (h : Nat.Coprime n 30) (d : Bool) (l : Line n)
    {a b : Label n} (hf : a.1 = b.1) (he : mate d l a = mate d l b) : a = b := by
  rcases l with ⟨_ | f, ⟨k, z⟩⟩
  · exact mate_color_inj d _ he
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  change i = j at hf
  subst j
  have hh := congrArg Prod.snd he
  refine Prod.ext rfl (show x = y from ?_)
  cases f <;> cases d <;> simp [mate, across, shade, axis, sigma, rho, row, column] at hh
  · exact (unit_three h).mul_left_cancel hh
  · unfold sign at hh
    split at hh
    · apply (unit_two h).mul_left_cancel
      linear_combination -hh
    · apply (unit_four h).mul_left_cancel
      linear_combination -hh
  · unfold sign at hh
    split at hh
    · apply (unit_four h).mul_left_cancel
      linear_combination hh
    · apply (unit_two h).mul_left_cancel
      linear_combination hh
  · exact (unit_three h).mul_left_cancel hh

lemma fixed_half_unique (h : Nat.Coprime n 30) (d : Bool) (l : Line n)
    {a b : Label n} (hf : a.1 = b.1) (ha : mate d l a = axis d l a)
    (hb : mate d l b = axis d l b) : a = b := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  change i = j at hf
  subst j
  have hx := congrArg Prod.snd ha
  have hy := congrArg Prod.snd hb
  refine Prod.ext rfl (show x = y from ?_)
  rcases l with ⟨_ | (_ | _), ⟨k, z⟩⟩ <;> cases d <;>
    simp only [mate, across, shade, axis, sigma, rho, row, column, Bool.false_eq_true,
      if_false, if_true, reduceCtorEq] at hx hy
  · apply (unit_two h).mul_left_cancel
    linear_combination hy - hx
  · apply (unit_two h).mul_left_cancel
    linear_combination hx - hy
  · apply (unit_three h).mul_left_cancel
    linear_combination hx - hy
  · unfold sign at hx hy
    split at hx <;> rename_i hh <;> simp [hh] at hy
    · linear_combination hy - hx
    · apply (unit_five h).mul_left_cancel
      linear_combination hy - hx
  · unfold sign at hx hy
    split at hx <;> rename_i hh <;> simp [hh] at hy
    · apply (unit_five h).mul_left_cancel
      linear_combination hx - hy
    · linear_combination hx - hy
  · apply (unit_three h).mul_left_cancel
    linear_combination hy - hx

end LinearArboricity.Dense.Template
