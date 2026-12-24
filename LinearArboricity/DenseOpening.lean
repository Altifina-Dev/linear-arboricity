import LinearArboricity.DenseLaunch

/-! Charges and reservations for the initial switches. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {E : Type*} {n : ℕ} {S T : Finset (Pivot n)} {s : Pivot n}
    {Z : Pivot n → Finset (Exit n)} {ω : Placement n} {P Q : Finset (Cell n)}
    {t : ℕ} {z : Pivot n → Label n} {M : WalkMarks n}

noncomputable def openingCost (S : Finset (Pivot n)) (Z : Pivot n → Finset (Exit n))
    (l : Line n) : ℕ :=
  (S.filter fun s => ∃ e ∈ Z s, (none, e.2.2) = l).card

lemma openingCost_mono (h : S ⊆ T) (Z : Pivot n → Finset (Exit n)) (l : Line n) :
    openingCost S Z l ≤ openingCost T Z l := card_le_card (filter_subset_filter _ h)

lemma openingCost_increase (hs : s ∉ S) {e} (he : e ∈ Z s) :
    openingCost S Z (none, e.2.2) < openingCost (insert s S) Z (none, e.2.2) := by
  apply card_lt_card
  refine ⟨filter_subset_filter _ (subset_insert _ _), fun hh => hs ?_⟩
  exact (mem_filter.mp (hh (mem_filter.mpr ⟨mem_insert_self _ _, e, he, rfl⟩))).1

lemma openingCost_le (S : Finset (Pivot n)) (A : Finset E) (s : E → Pivot n) (e : E → Exit n)
    (l : Line n) : openingCost S (launchExits A s e) l ≤
      (A.filter fun a => (e a).2.2 = l.2).card := by
  refine le_trans ?_ (card_image_le (f := s))
  apply card_le_card
  intro u hu
  obtain ⟨_, v, hv, he⟩ := mem_filter.mp hu
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  obtain ⟨ha, ha'⟩ := mem_filter.mp ha
  exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, congrArg Prod.snd he⟩, ha'⟩

structure Begun (Q : Finset (Cell n)) (S : Finset (Pivot n)) (t : ℕ)
    (ω : Placement n) (Z : Pivot n → Finset (Exit n)) (M : WalkMarks n)
    (z : Pivot n → Label n) : Prop where
  bounds : WalkMarks.Bounds Q t S.card (openingCost S Z) M
  used : M.used = S
  rows : ∀ s ∈ S, s.row.1 ≠ (z s).1
  occupied : ∀ s ∈ S, newly ω s (z s) (Z s) ⊆ M.all
  fresh : ∀ s ∈ S, Disjoint (newly ω s (z s) (Z s)) Q
  separate : ∀ s ∈ S, ∀ u ∈ S, s ≠ u →
    Disjoint (newly ω s (z s) (Z s)) (newly ω u (z u) (Z u))
  kept : ∀ s ∈ S, ∀ e ∈ Z s, ahead ω s.ink (z s) e ∈ M.next

lemma begun_empty (hq : ∀ l, (slice Q l).card ≤ t) (ω : Placement n)
    (Z : Pivot n → Finset (Exit n)) :
    Begun Q ∅ t ω Z (WalkMarks.start Q) (fun _ => (false, 0)) := by
  refine ⟨?_, rfl, by simp, by simp, by simp, by simp, by simp⟩
  simpa [openingCost] using WalkMarks.bounds_start hq

variable [NeZero n]

lemma Begun.insert (h : Begun Q S t ω Z M z) (hs : s ∉ S) (hq : s.2.2 ∈ Q)
    (he : (Z s).card ≤ 2) {y : Label n} (hy : Continuing M.all t ω s (Z s) y) :
    Begun Q (insert s S) t ω Z (M.advance ω s y (Z s)) (Function.update z s y) := by
  have hh (u) (hu : u ∈ S) : Function.update z s y u = z u :=
    Function.update_of_ne (show u ≠ s from fun h => hs (h ▸ hu)) _ _
  have hf (u) (hu : u ∈ S) : Disjoint (newly ω s y (Z s)) (newly ω u (z u) (Z u)) :=
    hy.fresh.mono_right (h.occupied u hu)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hs]
    exact h.bounds.advance hy he (mem_union_left _ hq) (by rwa [h.used])
      (openingCost_mono (subset_insert _ _) Z) (fun _ hv => openingCost_increase hs hv)
  · simp [WalkMarks.advance, WalkMarks.add, h.used]
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · rw [Function.update_self]
      exact hy.1
    rw [hh u hu]
    exact h.rows _ hu
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · rw [Function.update_self]
      exact subset_union_right
    rw [hh u hu]
    exact (h.occupied _ hu).trans subset_union_left
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · rw [Function.update_self]
      exact hy.fresh.mono_right h.bounds.init
    rw [hh u hu]
    exact h.fresh _ hu
  · intro u hu v hv hn
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact False.elim (hn rfl)
    · rw [Function.update_self, hh v hv']
      exact hf _ hv'
    · rw [hh u hu', Function.update_self]
      exact (hf _ hu').symm
    rw [hh u hu', hh v hv']
    exact h.separate _ hu' _ hv' hn
  · intro u hu e hev
    rcases mem_insert.mp hu with rfl | hu
    · rw [Function.update_self]
      exact mem_union_right _ (mem_image_of_mem _ hev)
    rw [hh u hu]
    exact mem_union_left _ (h.kept _ hu e hev)

end LinearArboricity.Dense.Template
