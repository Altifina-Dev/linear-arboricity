import LinearArboricity.DensePlan

/-! A choice of a single vertex for a triple of colors, with the three
strands through that vertex reserved simultaneously. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {E : Type*} {n : ℕ}

noncomputable def rowAt (ω : Placement n) (i : Ink n) (z : Label n) : Label n :=
  toRow ((order i.1).symm 0) i.2 ((ω (i.1, some 0)).symm z)

noncomputable def reserved (ω : Placement n) (z : Label n) (i : Ink n) : Cell n :=
  (i.2, rowAt ω i z)

lemma rowAt_inj (ω : Placement n) (i : Ink n) : Function.Injective (rowAt ω i) := by
  intro u v he
  unfold rowAt toRow at he
  split at he
  · exact (ω _).symm.injective he
  · exact (ω _).symm.injective (row_injective _ he)

noncomputable def fixedCount (B : Finset E) (R : E → Finset (Ink n)) (l : Line n) :=
  (B.filter fun e => ∃ i ∈ R e, (none, i.2) = l).card

lemma fixedCount_mono {B C : Finset E} (h : B ⊆ C) (R : E → Finset (Ink n)) (l : Line n) :
    fixedCount B R l ≤ fixedCount C R l := card_le_card (filter_subset_filter _ h)

lemma fixedCount_insert {B : Finset E} {e : E} (he : e ∉ B) {R : E → Finset (Ink n)} {l : Line n}
    (h : ∃ i ∈ R e, (none, i.2) = l) :
    fixedCount (insert e B) R l = fixedCount B R l + 1 := by
  unfold fixedCount
  rw [filter_insert, if_pos h, card_insert_of_notMem]
  exact fun ha => he (mem_filter.mp ha).1

variable [NeZero n] {B : Finset E} {R : E → Finset (Ink n)}
  {P Q : Finset (Cell n)} {t u w : ℕ} {ω : Placement n} {e : E} {z : Label n}

def Free (P : Finset (Cell n)) (t : ℕ) (ω : Placement n) (D : Finset (Ink n)) (z : Label n) :
    Prop := ∀ i ∈ D, rowAt ω i z ∉ denied P t (none, i.2)

lemma free_exists (ω : Placement n) (ht : 0 < t) (hs : P.card ≤ u * t)
    (hc : ∀ l, (slice P l).card ≤ t + 2 + 3 * w)
    (hw : 3 * (t + 2 + 3 * w + 2 * u) < 2 * n) {D : Finset (Ink n)} (hD : D.card ≤ 3) :
    ∃ z, Free P t ω D z := by
  let A := fun i : Ink n => univ.filter fun z => rowAt ω i z ∈ denied P t (none, i.2)
  have he (i) : (A i).card ≤ t + 2 + 3 * w + 2 * u := by
    refine le_trans ?_ ((denied_card ht hs (none, i.2)).trans (Nat.add_le_add_right (hc _) _))
    exact card_le_card_of_injOn _ (fun _ hz => (mem_filter.mp hz).2) (rowAt_inj ω i).injOn
  have hh : (D.biUnion A).card < (univ : Finset (Label n)).card := by
    rw [card_univ, label_card]
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum (fun i _ => he i))) ?_
    rw [sum_const, smul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hD) hw
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨z, fun i hi h => hz (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)⟩

lemma free_cap (he : e ∉ B) (hD : (R e).card ≤ 3) (hz : Free P t ω (R e) z)
    (hc : ∀ l, (slice P l).card ≤ t + 2 + 3 * fixedCount B R l) (l : Line n) :
    (slice (P ∪ (R e).image (reserved ω z)) l).card ≤
      t + 2 + 3 * fixedCount (insert e B) R l := by
  rw [slice_union]
  let A := slice ((R e).image (reserved ω z)) l
  have ha : A.card ≤ 3 := (card_filter_le _ _).trans (card_image_le.trans hD)
  by_cases hh : ∃ i ∈ R e, (none, i.2) = l
  · rw [fixedCount_insert he hh]
    refine (card_union_le _ A).trans ?_
    have := hc l
    omega
  by_cases hn : A.Nonempty
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hu : l.1 ≠ none := by
      intro h
      rw [h] at he
      exact hh ⟨i, hi, Prod.ext h.symm he⟩
    have hs := (allowed (hz i hi)).2 l.1 hu
    change (slice P (l.1, read l.1 (reserved ω z i))).card < t at hs
    rw [he, Prod.mk.eta] at hs
    refine (card_union_le _ A).trans ?_
    omega
  · change (slice P l ∪ A).card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, union_empty]
    exact (hc l).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (fixedCount_mono (subset_insert _ _) R l)) _)

end LinearArboricity.Dense.Template
