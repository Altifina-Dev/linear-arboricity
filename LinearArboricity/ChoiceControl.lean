import LinearArboricity.ChoiceVicinity

/-!
# Changes of control counts

If a trial changes, a vertex can switch from lost to covered only through
a matching edge meeting the changed trial. At most three such edges belong
to a matching, and they contain at most nine vertices in all.
-/

open scoped Classical
open Finset

namespace LinearArboricity.Cycles.Nibble

open Sampling

universe u

variable {W J Z : Type u} [Fintype Z] {E : J → Finset W} {A : Finset J}
    {k : ℕ} {F : Z → Finset W} {link : J ↪ Z} {x : W}

noncomputable def localSet (F : Z → Finset W) (S : Finset W) := S.biUnion (vicinity F)

def check (E : J → Finset W) (F : Z → Finset W) (link : J ↪ Z)
    (A : Finset J) (b : Bool) (z : Z → Bool) (x : W) : Prop :=
  if b then Alive F z x else Lost E F link A z x

theorem Trials.check_reads (a : Trials E A k F link) (S : Finset W) (b : Bool) :
    Reads (tests S (check E F link A b)) (localSet F S) := by
  refine tests_reads _ _ _ ?_
  intro z z' he x hx
  have hn := fun i hi ↦ he i (mem_biUnion.mpr ⟨x, hx, hi⟩)
  have ha : Alive F z x ↔ Alive F z' x := by
    refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
    have h := mem_trialsAt.mp hi
    rw [hn i (mem_vicinity.mpr ⟨i, h, x, h, h⟩)]
  have hc : Covered E F link A z x ↔ Covered E F link A z' x := by
    refine exists_congr fun j ↦ and_congr_right fun hj ↦ and_congr_right fun h ↦ ?_
    have hu := a.vicinity_region hj h
    have hu' : link j ∈ region F (E j) := mem_region.mpr ⟨x, h, by rw [a.same _ hj]; exact h⟩
    unfold Isolated
    rw [hn _ (hu hu')]
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [hn i (hu hi)]
  simp only [check, Lost, ha, hc]

noncomputable def meeting (E : J → Finset W) (F : Z → Finset W) (link : J ↪ Z)
    (A : Finset J) (z : Z → Bool) (i : Z) :=
  (select E F link A z).filter fun j ↦ i ∈ region F (E j)

theorem Trials.meeting_bound (a : Trials E A k F link) (z : Z → Bool) (i : Z) :
    (meeting E F link A z i).card ≤ 3 := by
  let R := meeting E F link A z i
  have hm (j : J) (hj : j ∈ R) : ∃ x ∈ E j, x ∈ F i := mem_region.mp (mem_filter.mp hj).2
  choose f hf hg using hm
  rw [← card_attach]
  refine le_trans (card_le_card_of_injOn (s := R.attach) (t := F i)
    (fun j ↦ f j.val j.property) (fun j _ ↦ hg _ _) ?_) (a.size i)
  intro j _ l _ he
  change f j.val j.property = f l.val l.property at he
  refine Subtype.ext (by_contra fun hn ↦ ?_)
  exact disjoint_left.mp (a.selected z j.val (mem_filter.mp j.property).1 l.val
    (mem_filter.mp l.property).1 hn) (hf _ j.property) (he.symm ▸ hf _ l.property)

private theorem Trials.change_once (a : Trials E A k F link) (S : Finset W)
    (b : Bool) (i : Z) (z z' : Z → Bool) (he : ∀ j, j ≠ i → z j = z' j) :
    tests S (check E F link A b) z ≤ tests S (check E F link A b) z' + 12 := by
  let R := meeting E F link A z' i
  have hr : (R.biUnion E).card ≤ 9 := by
    have hs (j) (hj : j ∈ R) : (E j).card ≤ 3 := by
      rw [← a.same j (mem_select.mp (mem_filter.mp hj).1).1]
      exact a.size _
    refine card_biUnion_le.trans ((sum_le_sum hs).trans ?_)
    rw [sum_const, smul_eq_mul]
    have h : R.card ≤ 3 := a.meeting_bound _ _
    omega
  have hd : (F i ∪ R.biUnion E).card ≤ 12 :=
    (card_union_le _ _).trans (Nat.add_le_add (a.size i) hr)
  have hs : S.filter (check E F link A b z) ⊆ S.filter (check E F link A b z') ∪
      (F i ∪ R.biUnion E) := by
    intro x hx
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    by_cases hi : x ∈ F i
    · exact mem_union_right _ (mem_union_left _ hi)
    have ha : Alive F z x ↔ Alive F z' x := by
      refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
      rw [he j (fun h ↦ hi (h ▸ mem_trialsAt.mp hj))]
    by_cases ho : x ∈ R.biUnion E
    · exact mem_union_right _ (mem_union_right _ ho)
    have hc : Covered E F link A z' x → Covered E F link A z x := by
      rintro ⟨j, hj, hx, hz⟩
      have hn : i ∉ region F (E j) := fun h ↦ ho
        (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_select.mpr ⟨hj, hz⟩, h⟩, hx⟩)
      have hl : link j ≠ i := fun h ↦ hn
        (mem_region.mpr ⟨x, hx, by rw [← h, a.same _ hj]; exact hx⟩)
      exact ⟨j, hj, hx, (he _ hl).trans hz.1, fun l h h' ↦
        (he l (fun e ↦ hn (e ▸ h))).trans (hz.2 l h h')⟩
    refine mem_union_left _ (mem_filter.mpr ⟨hx, ?_⟩)
    cases b <;> simp only [check, Lost, Bool.false_eq_true, if_false, if_true] at h ⊢
    · exact ⟨mt ha.mpr h.1, mt hc h.2⟩
    · exact ha.mp h
  have hu := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hd _))
  unfold tests
  exact_mod_cast hu

theorem Trials.check_changes (a : Trials E A k F link) (S : Finset W) (b : Bool) :
    Changes (tests S (check E F link A b)) (localSet F S) (fun _ ↦ 12) := by
  intro i _ z z' he
  rw [abs_le]
  exact ⟨by linarith only [a.change_once S b i z' z (fun j hj ↦ (he j hj).symm)],
    by linarith only [a.change_once S b i z z' he]⟩

end LinearArboricity.Cycles.Nibble
