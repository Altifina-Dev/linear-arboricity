import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The two halves of the Latin square and the two end matchings in v44 §5. -/

namespace LinearArboricity.Dense.Template

abbrev Label (n : ℕ) := Bool × ZMod n

variable {n : ℕ}

def sign (i : Bool) (x : ZMod n) : ZMod n := if i then -x else x

def color (a b : Label n) : Label n :=
  (a.1 ^^ b.1, sign a.1 (a.2 + b.2))

def column (c a : Label n) : Label n :=
  (a.1 ^^ c.1, sign a.1 c.2 - a.2)

def row (c b : Label n) : Label n :=
  (b.1 ^^ c.1, sign (b.1 ^^ c.1) c.2 - b.2)

def rho (c a : Label n) : Label n := (a.1 ^^ c.1, 3 * c.2 - a.2)

def sigma (c b : Label n) : Label n := (b.1 ^^ (!c.1), 1 - 3 * c.2 - b.2)

def lastRow (c a : Label n) : Label n := row c (sigma c (column c a))

def tour (c a : Label n) : Label n := lastRow c (rho c a)

@[simp] lemma row_column (c a : Label n) : row c (column c a) = a := by
  rcases c with ⟨h, g⟩
  rcases a with ⟨i, x⟩
  cases h <;> cases i <;> simp [row, column]

@[simp] lemma column_row (c b : Label n) : column c (row c b) = b := by
  rcases c with ⟨h, g⟩
  rcases b with ⟨i, x⟩
  cases h <;> cases i <;> simp [row, column]

@[simp] lemma color_column (c a : Label n) : color a (column c a) = c := by
  rcases c with ⟨h, g⟩
  rcases a with ⟨i, x⟩
  cases h <;> cases i <;> simp [color, column, sign]

@[simp] lemma column_color (a b : Label n) : column (color a b) a = b := by
  rcases b with ⟨h, g⟩
  rcases a with ⟨i, x⟩
  cases h <;> cases i <;> simp [color, column, sign]

lemma column_injective (c : Label n) : Function.Injective (column c) :=
  Function.LeftInverse.injective (row_column c)

lemma row_injective (c : Label n) : Function.Injective (row c) :=
  Function.LeftInverse.injective (column_row c)

@[simp] lemma rho_rho (c a : Label n) : rho c (rho c a) = a := by
  rcases c with ⟨h, g⟩
  rcases a with ⟨i, x⟩
  cases h <;> cases i <;> simp [rho]

@[simp] lemma sigma_sigma (c b : Label n) : sigma c (sigma c b) = b := by
  rcases c with ⟨h, g⟩
  rcases b with ⟨i, x⟩
  cases h <;> cases i <;> simp [sigma]

@[simp] lemma lastRow_lastRow (c a : Label n) : lastRow c (lastRow c a) = a := by
  simp [lastRow]

lemma tour_flip (c a : Label n) : (tour c a).1 = !a.1 := by
  rcases c with ⟨h, g⟩
  rcases a with ⟨i, x⟩
  cases h <;> cases i <;> rfl

lemma tour_twice (c a : Label n) : tour c (tour c a) = (a.1, a.2 - 2) := by
  rcases c with ⟨h, g⟩
  rcases a with ⟨i, x⟩
  cases h <;> cases i <;> simp [tour, lastRow, rho, sigma, row, column, sign] <;> ring

lemma unit_two (h : Nat.Coprime n 30) : IsUnit (2 : ZMod n) := by
  have hh : Nat.Coprime 2 n := h.symm.of_dvd_left (by decide)
  simpa using (ZMod.isUnit_iff_coprime 2 n).mpr hh

lemma unit_three (h : Nat.Coprime n 30) : IsUnit (3 : ZMod n) := by
  have hh : Nat.Coprime 3 n := h.symm.of_dvd_left (by decide)
  simpa using (ZMod.isUnit_iff_coprime 3 n).mpr hh

lemma rho_unique [NeZero n] (h : Nat.Coprime n 30) (a b : Label n) :
    ∃! c, rho c a = b := by
  have hi : Function.Injective (fun c => rho c a) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hij
    rcases a with ⟨k, z⟩
    simp only [rho, Prod.mk.injEq, sub_left_inj] at hij
    have := (unit_three h).mul_left_cancel hij.2
    subst y
    cases i <;> cases j <;> cases k <;> simp_all
  obtain ⟨c, hc⟩ := Finite.injective_iff_surjective.mp hi b
  exact ⟨c, hc, fun c' hc' => hi (hc'.trans hc.symm)⟩

lemma sigma_unique [NeZero n] (h : Nat.Coprime n 30) (a b : Label n) :
    ∃! c, sigma c a = b := by
  have hi : Function.Injective (fun c => sigma c a) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hij
    rcases a with ⟨k, z⟩
    simp only [sigma, Prod.mk.injEq, sub_left_inj, sub_right_inj] at hij
    have := (unit_three h).mul_left_cancel hij.2
    subst y
    cases i <;> cases j <;> cases k <;> simp_all
  obtain ⟨c, hc⟩ := Finite.injective_iff_surjective.mp hi b
  exact ⟨c, hc, fun c' hc' => hi (hc'.trans hc.symm)⟩

lemma fixed_exists (h : Nat.Coprime n 30) (c : Label n) :
    (∃ a, rho c a = a) ∨ ∃ a, lastRow c a = a := by
  have half (x : ZMod n) : ∃ y, x - y = y := by
    let y := (2 : ZMod n)⁻¹ * x
    have he : 2 * y = x := by
      unfold y
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ (unit_two h), one_mul]
    exact ⟨y, sub_eq_iff_eq_add.mpr (by rw [← two_mul, he])⟩
  rcases c with ⟨h, g⟩
  cases h
  · obtain ⟨x, hx⟩ := half (3 * g)
    exact .inl ⟨(false, x), Prod.ext rfl hx⟩
  · obtain ⟨x, hx⟩ := half (1 - 3 * g)
    let b : Label n := (false, x)
    let c : Label n := (true, g)
    have hs : sigma c b = b := Prod.ext rfl hx
    refine .inr ⟨row c b, ?_⟩
    change lastRow c (row c b) = row c b
    rw [lastRow, column_row, hs]

end LinearArboricity.Dense.Template
