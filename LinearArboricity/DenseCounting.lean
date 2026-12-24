import LinearArboricity.DenseLabeled

/-! The counting rule of §5.2. A cell is stored by its color and row.
Its other coordinate is recovered from the Latin square. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

abbrev Cell (n : ℕ) := Label n × Label n

variable {n : ℕ}

def read (r : Option Bool) (x : Cell n) : Label n :=
  match r with
  | none => x.1
  | some d => tag d x.1 x.2

def entry (l : Line n) (a : Label n) : Cell n :=
  (shade l a, axis false l a)

lemma read_entry (l : Line n) (a : Label n) : read l.1 (entry l a) = l.2 := by
  rcases l with ⟨_ | (_ | _), b⟩ <;> simp [read, entry, shade, tag, axis]

lemma entry_inj (l : Line n) : Function.Injective (entry l) := by
  intro a b he
  by_cases h : l.1 = none
  · rcases l with ⟨r, c⟩
    change r = none at h
    subst r
    exact congrArg Prod.snd he
  · simpa [entry, shade, h] using congrArg Prod.fst he

lemma on_line (l : Line n) (x : Cell n) (h : read l.1 x = l.2) : ∃ a, entry l a = x := by
  rcases x with ⟨c, a⟩
  rcases l with ⟨_ | (_ | _), b⟩
  · change c = b at h
    exact ⟨a, h ▸ rfl⟩
  · change a = b at h
    exact ⟨c, h ▸ rfl⟩
  · change column c a = b at h
    subst b
    exact ⟨c, Prod.ext rfl (row_column c a)⟩

lemma read_entry_inj {l : Line n} {r : Option Bool} (hr : r ≠ l.1) :
    Function.Injective (fun a => read r (entry l a)) := by
  cases r with
  | none =>
    intro a b he
    simpa [read, entry, shade, Ne.symm hr] using he
  | some d =>
    have he (a) : read (some d) (entry l a) = axis d l a := tag_axis l a d
    simp_rw [he]
    exact axis_inj d l (Ne.symm hr)

def slice (P : Finset (Cell n)) (l : Line n) : Finset (Cell n) :=
  P.filter fun x => read l.1 x = l.2

lemma slice_union (P Q : Finset (Cell n)) (l : Line n) :
    slice (P ∪ Q) l = slice P l ∪ slice Q l := by simp [slice, filter_union]

variable [NeZero n]

lemma slice_card (P : Finset (Cell n)) (l : Line n) :
    (slice P l).card = (univ.filter fun a => entry l a ∈ P).card := by
  have he : slice P l = (univ.filter fun a => entry l a ∈ P).image (entry l) := by
    ext x
    simp only [slice, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hx, h⟩
      obtain ⟨a, rfl⟩ := on_line l x h
      exact ⟨a, hx, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ha, read_entry l a⟩
  rw [he, card_image_of_injective _ (entry_inj l)]

lemma slice_sum (P : Finset (Cell n)) (r : Option Bool) :
    ∑ a, (slice P (r, a)).card = P.card := by
  simpa [slice] using sum_card_fiberwise_eq_card_filter P univ (read r)

noncomputable def crowded (P : Finset (Cell n)) (t : ℕ) (r : Option Bool) :
    Finset (Label n) := univ.filter fun a => t ≤ (slice P (r, a)).card

lemma crowded_card (P : Finset (Cell n)) (t : ℕ) (r : Option Bool) :
    (crowded P t r).card * t ≤ P.card := by
  calc
    _ = ∑ _ ∈ crowded P t r, t := by simp
    _ ≤ ∑ a ∈ crowded P t r, (slice P (r, a)).card :=
      sum_le_sum (fun _ ha => (mem_filter.mp ha).2)
    _ ≤ ∑ a, (slice P (r, a)).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := slice_sum _ _

noncomputable def denied (P : Finset (Cell n)) (t : ℕ) (l : Line n) : Finset (Label n) :=
  (univ.filter fun a => entry l a ∈ P) ∪
    (univ.erase l.1).biUnion fun r =>
      univ.filter fun a => read r (entry l a) ∈ crowded P t r

lemma denied_card {P : Finset (Cell n)} {t u : ℕ} (ht : 0 < t)
    (hs : P.card ≤ u * t) (l : Line n) :
    (denied P t l).card ≤ (slice P l).card + 2 * u := by
  have hh (r) (hr : r ∈ univ.erase l.1) :
      (univ.filter fun a => read r (entry l a) ∈ crowded P t r).card ≤ u := by
    refine le_trans ?_ (Nat.le_of_mul_le_mul_right ((crowded_card P t r).trans hs) ht)
    exact card_le_card_of_injOn _ (fun _ ha => (mem_filter.mp ha).2)
      (read_entry_inj (mem_erase.mp hr).1).injOn
  rw [denied, slice_card]
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine card_biUnion_le.trans ((sum_le_sum hh).trans ?_)
  simp [card_erase_of_mem]

omit [NeZero n] in
lemma slice_insert_other {P : Finset (Cell n)} {l : Line n} {x : Cell n}
    (h : read l.1 x ≠ l.2) : slice (insert x P) l = slice P l := by
  simp [slice, filter_insert, h]

lemma allowed {P : Finset (Cell n)} {l : Line n} {t : ℕ} {a : Label n}
    (h : a ∉ denied P t l) :
    entry l a ∉ P ∧ ∀ r, r ≠ l.1 → (slice P (r, read r (entry l a))).card < t := by
  simp only [denied, mem_union, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase,
    and_true, crowded] at h
  exact ⟨(not_or.mp h).1, fun r hr => lt_of_not_ge (fun hh => h (.inr ⟨r, hr, hh⟩))⟩

end LinearArboricity.Dense.Template
