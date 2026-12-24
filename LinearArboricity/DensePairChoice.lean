import LinearArboricity.DenseCounting

/-! Simultaneous selection of two unused strands for each erased edge.
Both endpoints request the same new color. Every selected strand remains
unavailable for later requests. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {E : Type*} {n : ℕ}

noncomputable def charge (B : Finset E) (r : E → Bool → Line n) (l : Line n) : ℕ :=
  (B.filter fun e => ∃ d, r e d = l).card

lemma charge_mono {B C : Finset E} (h : B ⊆ C) (r : E → Bool → Line n) (l : Line n) :
    charge B r l ≤ charge C r l := card_le_card (filter_subset_filter _ h)

lemma charge_insert {B : Finset E} {e : E} (he : e ∉ B) {r : E → Bool → Line n} {l : Line n}
    (h : ∃ d, r e d = l) : charge (insert e B) r l = charge B r l + 1 := by
  unfold charge
  rw [filter_insert, if_pos h, card_insert_of_notMem]
  exact fun ha => he (mem_filter.mp ha).1

variable {B : Finset E} {r : E → Bool → Line n} {P Q : Finset (Cell n)} {t u w : ℕ}

def added (P : Finset (Cell n)) (r : E → Bool → Line n) (e : E) (a : Label n) : Finset (Cell n) :=
  P ∪ {entry (r e false) a, entry (r e true) a}

lemma added_card (P : Finset (Cell n)) (r : E → Bool → Line n) (e : E) (a : Label n) :
    (added P r e a).card ≤ P.card + 2 :=
  (card_union_le _ _).trans (Nat.add_le_add_left card_le_two _)

lemma added_slice (P : Finset (Cell n)) (r : E → Bool → Line n) (e : E) (a : Label n)
    (l : Line n) : (slice (added P r e a) l).card ≤ (slice P l).card + 2 := by
  rw [added, slice_union]
  exact (card_union_le _ _).trans (Nat.add_le_add_left ((card_filter_le _ _).trans card_le_two) _)

variable [NeZero n]

lemma added_cap {e : E} {a : Label n} (he : e ∉ B)
    (h : ∀ l, (slice P l).card ≤ t + 1 + 2 * charge B r l)
    (ha : ∀ d, a ∉ denied P t (r e d)) (l : Line n) :
    (slice (added P r e a) l).card ≤ t + 1 + 2 * charge (insert e B) r l := by
  by_cases hf : ∃ d, r e d = l
  · rw [charge_insert he hf]
    have := h l
    have := added_slice P r e a l
    omega
  by_cases hh : ∃ d, read l.1 (entry (r e d) a) = l.2
  · obtain ⟨d, hd⟩ := hh
    have hr : l.1 ≠ (r e d).1 := by
      intro heq
      rw [heq, read_entry] at hd
      exact hf ⟨d, Prod.ext heq.symm hd⟩
    have hs := (allowed (ha d)).2 l.1 hr
    rw [hd, Prod.mk.eta] at hs
    have := added_slice P r e a l
    omega
  · have hs : slice (added P r e a) l = slice P l := by
      unfold added
      rw [union_insert, union_singleton, slice_insert_other, slice_insert_other]
      · exact fun h => hh ⟨true, h⟩
      · exact fun h => hh ⟨false, h⟩
    rw [hs]
    exact (h l).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (charge_mono (subset_insert _ _) r l)) _)

lemma pair_available (ht : 0 < t) (hs : P.card ≤ u * t)
    (hc : ∀ l, (slice P l).card ≤ t + 1 + 2 * w)
    (hw : 2 * (t + 1 + 2 * w + 2 * u) < 2 * n) (R : Bool → Line n) :
    ∃ a, ∀ d, a ∉ denied P t (R d) := by
  have he (d) : (denied P t (R d)).card ≤ t + 1 + 2 * w + 2 * u :=
    (denied_card ht hs _).trans (Nat.add_le_add_right (hc _) _)
  have hn : (denied P t (R false) ∪ denied P t (R true)).card < (univ : Finset (Label n)).card := by
    rw [card_univ, label_card]
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    have := he false
    have := he true
    omega
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hn
  refine ⟨a, fun d => ?_⟩
  cases d
  · exact fun h => ha (mem_union.mpr (.inl h))
  · exact fun h => ha (mem_union.mpr (.inr h))

structure Routed (B : Finset E) (r : E → Bool → Line n) (Q P : Finset (Cell n))
    (t : ℕ) (g : E → Label n) : Prop where
  extends_marks : Q ⊆ P
  total : P.card ≤ Q.card + 2 * B.card
  cap : ∀ l, (slice P l).card ≤ t + 1 + 2 * charge B r l
  chosen : ∀ e ∈ B, ∀ d, entry (r e d) (g e) ∈ P \ Q
  separate : ∀ e ∈ B, ∀ f ∈ B, ∀ d d',
    entry (r e d) (g e) = entry (r f d') (g f) → e = f

lemma Routed.insert {e : E} {a : Label n} {g : E → Label n}
    (h : Routed B r Q P t g) (he : e ∉ B) (ha : ∀ d, a ∉ denied P t (r e d)) :
    Routed (insert e B) r Q (added P r e a) t (Function.update g e a) := by
  have hp : P ⊆ added P r e a := subset_union_left
  have hn (d) : entry (r e d) a ∉ P := (allowed (ha d)).1
  have hg (f) (hf : f ∈ B) : Function.update g e a f = g f :=
    Function.update_of_ne (show f ≠ e from fun heq => he (heq ▸ hf)) _ _
  refine ⟨h.extends_marks.trans hp, ?_, added_cap he h.cap ha, ?_, ?_⟩
  · rw [card_insert_of_notMem he]
    have := h.total
    have := added_card P r e a
    omega
  · intro f hf d
    rcases mem_insert.mp hf with rfl | hf
    · rw [Function.update_self]
      refine mem_sdiff.mpr ⟨mem_union.mpr (.inr ?_), fun hh => hn d (h.extends_marks hh)⟩
      cases d <;> simp
    · rw [hg f hf]
      exact sdiff_subset_sdiff hp (Subset.refl _) (h.chosen f hf d)
  · intro f hf k hk d d'
    rcases mem_insert.mp hf with hfe | hf <;> rcases mem_insert.mp hk with hke | hk
    · exact fun _ => hfe.trans hke.symm
    · rw [hfe, Function.update_self, hg k hk]
      exact fun heq => False.elim (hn d (heq.symm ▸ (mem_sdiff.mp (h.chosen k hk d')).1))
    · rw [hke, Function.update_self, hg f hf]
      exact fun heq => False.elim (hn d' (heq ▸ (mem_sdiff.mp (h.chosen f hf d)).1))
    · rw [hg f hf, hg k hk]
      exact h.separate f hf k hk d d'

theorem route_pairs (ht : 0 < t) (hQ : ∀ l, (slice Q l).card ≤ t)
    (hs : Q.card + 2 * B.card ≤ u * t)
    (hc : ∀ l, charge B r l ≤ w) (hw : 2 * (t + 1 + 2 * w + 2 * u) < 2 * n) :
    ∃ P g, Routed B r Q P t g := by
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨Q, fun _ => (false, 0), Subset.refl _, by simp, ?_, by simp, by simp⟩
    intro l
    exact (hQ l).trans (by omega)
  | @insert e B he ih =>
    rw [card_insert_of_notMem he] at hs
    have hc' (l) := (charge_mono (subset_insert e B) r l).trans (hc l)
    obtain ⟨P, g, hg⟩ := ih (by omega) hc'
    obtain ⟨a, ha⟩ := pair_available ht (P := P) (u := u) (w := w)
      (by have := hg.total; omega)
      (fun l => (hg.cap l).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hc' l)) _))
      hw (r e)
    exact ⟨_, _, hg.insert he ha⟩

end LinearArboricity.Dense.Template
