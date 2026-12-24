import LinearArboricity.DensePurchase

/-! The load of a line throughout the walk construction. Each used
center has a batch, a step, and an underlying cell that was marked
initially or reserved as a continuation. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

abbrev Pivot (n : ℕ) := Batch × Fin 21 × Cell n

variable {n : ℕ} {S T : Finset (Pivot n)} {l : Line n} {P Q : Finset (Cell n)}

def pivotsOn (S : Finset (Pivot n)) (l : Line n) : Finset (Pivot n) :=
  S.filter fun s => read l.1 s.2.2 = l.2

lemma pivotsOn_mono (h : S ⊆ T) (l : Line n) : pivotsOn S l ⊆ pivotsOn T l :=
  filter_subset_filter _ h

lemma pivotsOn_bound (h : ∀ s ∈ S, s.2.2 ∈ P) (l : Line n) :
    (pivotsOn S l).card ≤ 231 * (slice P l).card := by
  let R := (univ : Finset Batch) ×ˢ ((univ : Finset (Fin 21)) ×ˢ slice P l)
  have he : R.card = 231 * (slice P l).card := by simp [R, Batch]; omega
  rw [← he]
  apply card_le_card
  intro s hs
  obtain ⟨hm, hh⟩ := mem_filter.mp hs
  exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨h s hm, hh⟩⟩⟩

lemma pivotsOn_increases (h : Disjoint T S) (hl : (pivotsOn T l).Nonempty) :
    (pivotsOn S l).card + 1 ≤ (pivotsOn (S ∪ T) l).card := by
  suffices hh : pivotsOn S l ⊂ pivotsOn (S ∪ T) l from card_lt_card hh
  refine ⟨pivotsOn_mono subset_union_left l, fun he => ?_⟩
  obtain ⟨s, hs⟩ := hl
  have hh := he (pivotsOn_mono (subset_union_right (s₁ := S)) l hs)
  exact disjoint_left.mp h (mem_filter.mp hs).1 (mem_filter.mp hh).1

structure WalkMarks (n : ℕ) where
  all : Finset (Cell n)
  next : Finset (Cell n)
  used : Finset (Pivot n)

namespace WalkMarks

def start (Q : Finset (Cell n)) : WalkMarks n := ⟨Q, ∅, ∅⟩

def add (M : WalkMarks n) (S : Finset (Pivot n)) (X Y : Finset (Cell n)) : WalkMarks n :=
  ⟨M.all ∪ X, M.next ∪ Y, M.used ∪ S⟩

/-- The parameter b counts the steps of the construction and r counts
the charges to fixed walk colors. Each step adds at most eleven cells. -/
structure Bounds (Q : Finset (Cell n)) (t b : ℕ) (r : Line n → ℕ) (M : WalkMarks n) : Prop where
  init : Q ⊆ M.all
  kept : M.next ⊆ M.all
  origin : ∀ s ∈ M.used, s.2.2 ∈ Q ∪ M.next
  total : M.all.card ≤ Q.card + 11 * b
  cap_next : ∀ l, (slice M.next l).card ≤ t + 11 + 11 * r l
  cap : ∀ l, (slice M.all l).card ≤ t + 11 + 11 * ((pivotsOn M.used l).card + r l)

variable {M : WalkMarks n} {t b d u w : ℕ} {r r' : Line n → ℕ} {X Y : Finset (Cell n)}

lemma bounds_start (hq : ∀ l, (slice Q l).card ≤ t) :
    Bounds Q t 0 (fun _ => 0) (start Q) := by
  refine ⟨Subset.refl _, empty_subset _, by simp [start], by simp [start], ?_, ?_⟩
  · intro l
    simp [start, slice]
  · intro l
    exact (hq l).trans (by omega)

structure Admissible (M : WalkMarks n) (Q : Finset (Cell n)) (t : ℕ)
    (S : Finset (Pivot n)) (X Y : Finset (Cell n)) (r r' : Line n → ℕ) : Prop where
  small : X.card ≤ 11
  keep : Y ⊆ X
  known : ∀ s ∈ S, s.2.2 ∈ Q ∪ M.next
  unused : Disjoint S M.used
  monotone : ∀ l, r l ≤ r' l
  charge_next : Changes M.all Y t (fun l => r l < r' l)
  charge : Changes M.all X t (fun l => (pivotsOn S l).Nonempty ∨ r l < r' l)

lemma Bounds.add (h : Bounds Q t b r M) (ha : Admissible M Q t S X Y r r') :
    Bounds Q t (b + 1) r' (M.add S X Y) := by
  refine ⟨h.init.trans subset_union_left, union_subset_union h.kept ha.keep, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hh : s.2.2 ∈ Q ∪ M.next := (mem_union.mp hs).elim (h.origin s) (ha.known s)
    exact union_subset_union (Subset.refl Q) (subset_union_left (s₂ := Y)) hh
  · refine (card_union_le _ _).trans ((Nat.add_le_add h.total ha.small).trans ?_)
    omega
  · intro l
    have hh : Changes M.next Y t (fun l => r l < r' l) :=
      fun l ht => ha.charge_next l (ht.trans (card_le_card (slice_mono h.kept l)))
    have hm := ha.monotone l
    exact hh.cap ((card_le_card ha.keep).trans ha.small) (h.cap_next l) (by omega)
      (fun hi => by omega)
  · intro l
    have hp := card_le_card (pivotsOn_mono (subset_union_left (s₁ := M.used) (s₂ := S)) l)
    have hm := ha.monotone l
    change (slice (M.all ∪ X) l).card ≤ t + 11 + 11 * ((pivotsOn (M.used ∪ S) l).card + r' l)
    refine ha.charge.cap ha.small (h.cap l) (by omega) ?_
    rintro (hl | hl)
    · have hh := pivotsOn_increases ha.unused hl
      omega
    · omega

def load (t d : ℕ) : ℕ := t + 11 + 11 * (231 * (t + (t + 11 + 11 * d)) + d)

lemma Bounds.sparse (h : Bounds Q t b r M) (hq : ∀ l, (slice Q l).card ≤ t)
    (hr : ∀ l, r l ≤ d) (l : Line n) : (slice M.all l).card ≤ load t d := by
  have hp := pivotsOn_bound h.origin l
  rw [slice_union] at hp
  have hc := card_union_le (slice Q l) (slice M.next l)
  have hs := h.cap_next l
  have hh := hr l
  have hh' := hq l
  have hu := h.cap l
  unfold load
  omega

lemma Bounds.capacity (h : Bounds Q t b r M) (hq : ∀ l, (slice Q l).card ≤ t)
    (ht : 0 < t) (hs : Q.card + 11 * b ≤ u * t)
    (hr : ∀ l, r l ≤ d) : Capacity M.all t u (load t d) :=
  ⟨ht, h.total.trans hs, h.sparse hq hr⟩

end WalkMarks

end LinearArboricity.Dense.Template
