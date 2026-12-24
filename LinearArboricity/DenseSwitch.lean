import LinearArboricity.DenseTemplateGraph

/-! The two fixed points and the switchable 2 × 2 subsquares of v44 §5.
An intercalate swap is a permutation in each row and each column, hence
preserves the incidence counts of every color at both ends of a step. -/

open scoped Classical

namespace LinearArboricity.Dense.Template

variable {n : ℕ}

private lemma half_unique (hc : Nat.Coprime n 30) (x : ZMod n) :
    ∃! y, x - y = y := by
  let y := (2 : ZMod n)⁻¹ * x
  have he : 2 * y = x := by
    unfold y
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ (unit_two hc), one_mul]
  refine ⟨y, sub_eq_iff_eq_add.mpr (by rw [← two_mul, he]), ?_⟩
  intro z hz
  apply (unit_two hc).mul_left_cancel
  rw [he, two_mul, ← sub_eq_iff_eq_add.mp hz]

lemma fixed_points (hc : Nat.Coprime n 30) (c : Label n) :
    ((∀ a, (rho c a).1 = a.1) ∧ (∀ b, (sigma c b).1 ≠ b.1) ∧
      (∀ i, ∃! x, rho c (i, x) = (i, x))) ∨
    ((∀ a, (rho c a).1 ≠ a.1) ∧ (∀ b, (sigma c b).1 = b.1) ∧
      (∀ i, ∃! x, sigma c (i, x) = (i, x))) := by
  rcases c with ⟨h, g⟩
  cases h
  · left
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i, x⟩
      cases i <;> rfl
    · rintro ⟨i, x⟩
      cases i <;> simp [sigma]
    · intro i
      simpa [rho] using half_unique hc (3 * g)
  · right
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i, x⟩
      cases i <;> simp [rho]
    · rintro ⟨i, x⟩
      cases i <;> rfl
    · intro i
      simpa [sigma] using half_unique hc (1 - 3 * g)

def auxiliary (c a a' : Label n) : Label n :=
  (!c.1, sign a.1 (a.2 - a'.2) - c.2)

lemma cross_colors {a a' : Label n} (c : Label n) (h : a.1 ≠ a'.1) :
    color a (column c a') = auxiliary c a a' ∧
    color a' (column c a) = auxiliary c a a' := by
  rcases a with ⟨i, x⟩
  rcases a' with ⟨j, y⟩
  rcases c with ⟨b, g⟩
  cases i <;> cases j <;> cases b <;>
    simp [auxiliary, color, column, sign] at h ⊢ <;> constructor <;> ring

lemma auxiliary_ne (c a a' : Label n) : auxiliary c a a' ≠ c := by
  intro he
  have h := congrArg Prod.fst he
  change (!c.1) = c.1 at h
  cases c.1 <;> simp_all

/-- All choices of a row in the other half. -/
def partner (a : Label n) (x : ZMod n) : Label n := (!a.1, x)

lemma partners (c a : Label n) :
    (∀ x, a.1 ≠ (partner a x).1) ∧ Function.Injective (partner a) ∧
      Function.Injective (fun x => column c (partner a x)) ∧
      Function.Injective (fun x => auxiliary c a (partner a x)) := by
  have hi : Function.Injective (partner a) := fun _ _ h => congrArg Prod.snd h
  refine ⟨?_, hi, (column_injective c).comp hi, ?_⟩
  · intro x
    simp [partner]
  · intro x y he
    have hh := congrArg Prod.snd he
    simp only [auxiliary, sign, partner] at hh
    split at hh <;> simpa using hh

noncomputable def intercalate (c a a' r b : Label n) : Label n :=
  color r ((if r = a ∨ r = a' then Equiv.swap (column c a) (column c a') else Equiv.refl _) b)

lemma intercalate_by_column {a a' : Label n} (c : Label n) (h : a.1 ≠ a'.1)
    (r b : Label n) :
    intercalate c a a' r b =
      color ((if b = column c a ∨ b = column c a' then Equiv.swap a a' else Equiv.refl _) r) b := by
  obtain ⟨hl, hr⟩ := cross_colors c h
  by_cases hb : b = column c a ∨ b = column c a'
  · rw [if_pos hb]
    by_cases ha : r = a ∨ r = a'
    · unfold intercalate
      rw [if_pos ha]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hl, hr]
    · have hnot := not_or.mp ha
      rw [intercalate, if_neg ha, Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
      rfl
  · have hnot := not_or.mp hb
    rw [intercalate, if_neg hb]
    split
    · rw [Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
      rfl
    · rfl

lemma switch_permutations {a a' : Label n} (c : Label n) (h : a.1 ≠ a'.1) :
    (∀ r, ∃ e : Equiv.Perm (Label n), ∀ b, intercalate c a a' r b = color r (e b)) ∧
    (∀ b, ∃ e : Equiv.Perm (Label n), ∀ r, intercalate c a a' r b = color (e r) b) := by
  constructor
  · intro r
    exact ⟨if r = a ∨ r = a' then Equiv.swap (column c a) (column c a') else Equiv.refl _,
      fun _ => rfl⟩
  · intro b
    exact ⟨if b = column c a ∨ b = column c a' then Equiv.swap a a' else Equiv.refl _,
      fun r => intercalate_by_column c h r b⟩

end LinearArboricity.Dense.Template
