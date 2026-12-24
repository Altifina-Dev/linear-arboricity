import LinearArboricity.DenseMeeting

/-! Charges for the counting rule in §5.3. We record the new R2
centers separately. Their lines can then be bounded without using
any bound on how often a center has been processed. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {n : ℕ} {P Q X Y : Finset (Cell n)} {t : ℕ} {l : Line n}
    {x : Cell n} {c a z : Label n}

def HitsLine (X : Finset (Cell n)) (l : Line n) : Prop := (slice X l).Nonempty

lemma hitsLine_of (hx : x ∈ X) (hl : read l.1 x = l.2) : HitsLine X l :=
  ⟨x, mem_filter.mpr ⟨hx, hl⟩⟩

lemma HitsLine.witness (h : HitsLine X l) : ∃ x ∈ X, read l.1 x = l.2 := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, mem_filter.mp hx⟩

lemma HitsLine.mono (h : HitsLine X l) (hxy : X ⊆ Y) : HitsLine Y l :=
  h.imp fun _ hx => filter_subset_filter _ hxy hx

lemma HitsLine.union : HitsLine (X ∪ Y) l ↔ HitsLine X l ∨ HitsLine Y l := by
  simp only [HitsLine, slice_union, union_nonempty]

lemma slice_mono (hxy : X ⊆ Y) (l : Line n) : slice X l ⊆ slice Y l :=
  filter_subset_filter _ hxy

def Changes (P X : Finset (Cell n)) (t : ℕ) (fee : Line n → Prop) : Prop :=
  ∀ l, t ≤ (slice P l).card → HitsLine X l → fee l

variable {fee : Line n → Prop}

lemma Changes.add (h : Changes P X t fee) (h' : Changes P Y t fee) :
    Changes P (X ∪ Y) t fee :=
  fun l he hh => (HitsLine.union.mp hh).elim (h l he) (h' l he)

lemma Changes.imp (h : Changes P X t fee) {fee' : Line n → Prop} (hf : ∀ l, fee l → fee' l) :
    Changes P X t fee' := fun l ht hh => hf _ (h l ht hh)

lemma Changes.cap (h : Changes P X t fee) {k b : ℕ}
    (hx : X.card ≤ k) (hb : (slice P l).card ≤ t + k + b)
    {d : ℕ} (hbd : b ≤ d) (hd : fee l → b + k ≤ d) :
    (slice (P ∪ X) l).card ≤ t + k + d := by
  rw [slice_union]
  by_cases hh : HitsLine X l
  · have hs : (slice X l).card ≤ k := (card_filter_le _ _).trans hx
    refine (card_union_le _ _).trans ?_
    have he := fun h' => hd (h l h' hh)
    omega
  · rw [not_nonempty_iff_eq_empty.mp hh, union_empty]
    omega

def three (c z : Label n) : Finset (Cell n) :=
  {(c, z), firstPartner c z, lastPartner c z}

def five (c a z : Label n) : Finset (Cell n) :=
  insert (crossFirst c a z, a) (insert (crossLast c a z, z) (three c z))

lemma three_card (c z : Label n) : (three c z).card ≤ 3 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans ?_) _)
  simp

lemma five_card (c a z : Label n) : (five c a z).card ≤ 5 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right (three_card c z) _)) _)

variable [NeZero n]

lemma denied_exempts {j : Line n} (hz : z ∉ denied P t j) (ht : t ≤ (slice P l).card)
    (he : read l.1 (entry j z) = l.2) : j = l := by
  have he' : l.1 = j.1 := by
    by_contra hn
    have hh := (allowed hz).2 l.1 hn
    rw [he, Prod.mk.eta] at hh
    exact Nat.not_lt_of_ge ht hh
  exact Prod.ext he'.symm ((read_entry j z).symm.trans (he' ▸ he))

lemma three_fresh (h : z ∉ avoidThree P t c) : Disjoint (three c z) P := by
  obtain ⟨h₁, h₂, h₃⟩ := three_allowed h
  have ha := (allowed h₁).1
  have hb := (allowed h₂).1
  have hc := (allowed h₃).1
  rw [disjoint_left]
  intro x hx
  simp only [three, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

lemma five_fresh (h : z ∉ avoidSwitch P t c a) : Disjoint (five c a z) P := by
  obtain ⟨h₁, h₂, h₃⟩ := switch_allowed h
  have hh := (allowed h₃).1
  rw [crossLast_cell] at hh
  rw [disjoint_left]
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact (allowed h₂).1
  rcases mem_insert.mp hx with rfl | hx
  · exact hh
  exact disjoint_left.mp (three_fresh h₁) hx

lemma three_changes (h : z ∉ avoidThree P t c) : Changes P (three c z) t (fun l => (none, c) = l) := by
  obtain ⟨h₁, h₂, h₃⟩ := three_allowed h
  intro l ht hl
  obtain ⟨x, hx, he⟩ := hl.witness
  simp only [three, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact denied_exempts h₁ ht he
  · exact denied_exempts h₂ ht he
  · exact denied_exempts h₃ ht he

lemma five_changes (h : z ∉ avoidSwitch P t c a) :
    Changes P (five c a z) t (fun l => read l.1 (c, a) = l.2) := by
  obtain ⟨h₁, h₂, h₃⟩ := switch_allowed h
  intro l ht hl
  obtain ⟨x, hx, he⟩ := hl.witness
  rcases mem_insert.mp hx with rfl | hx
  · rw [← denied_exempts h₂ ht he]
    rfl
  rcases mem_insert.mp hx with rfl | hx
  · rw [← crossLast_cell] at he
    rw [← denied_exempts h₃ ht he]
    rfl
  rw [← three_changes h₁ l ht (hitsLine_of hx he)]
  rfl

end LinearArboricity.Dense.Template
