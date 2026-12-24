import LinearArboricity.DenseGuard

/-! The position of a walk in a physical layer. A new row in a switch
determines each continuation row injectively, even across batches. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ}

noncomputable def arrive (ω : Placement n) (l : Layer) (i : Ink n) (a : Label n) : Label n :=
  ω (i.1, some l) (tag (direction l i.1) i.2 a)

noncomputable def atRow (ω : Placement n) (l : Layer) (i : Ink n) (v : Label n) : Label n :=
  axis false (some (direction l i.1), (ω (i.1, some l)).symm v) i.2

@[simp] lemma arrive_atRow (ω : Placement n) (l : Layer) (i : Ink n) (v : Label n) :
    arrive ω l i (atRow ω l i v) = v := by
  simp only [arrive, atRow, tag_entry, Equiv.apply_symm_apply]

@[simp] lemma atRow_arrive (ω : Placement n) (l : Layer) (i : Ink n) (a : Label n) :
    atRow ω l i (arrive ω l i a) = a := by
  simp only [arrive, atRow, Equiv.symm_apply_apply]
  cases direction l i.1 <;> simp [axis, tag]

lemma arrive_inj (ω : Placement n) (l : Layer) (i : Ink n) : Function.Injective (arrive ω l i) :=
  Function.LeftInverse.injective (atRow_arrive ω l i)

lemma atRow_inj (ω : Placement n) (l : Layer) (i : Ink n) : Function.Injective (atRow ω l i) :=
  Function.LeftInverse.injective (arrive_atRow ω l i)

lemma place_arrive (f : Frame U q n) (ω : Placement n) (l : Layer) (i : Ink n) (a : Label n) :
    f.place l (arrive ω l i a) = strand f ω i.1 i.2 a ((order i.1).symm l) := by
  have he : layer i.1 ((order i.1).symm l) = l := (order i.1).apply_symm_apply _
  rw [strand, he]
  rfl

lemma strand_atRow (f : Frame U q n) (ω : Placement n) (l : Layer) (i : Ink n) (v : Label n) :
    strand f ω i.1 i.2 (atRow ω l i v) ((order i.1).symm l) = f.place l v := by
  rw [← place_arrive f ω l i, arrive_atRow]

lemma owner_place (f : Frame U q n) (ω : Placement n) (l : Layer) (i : Ink n) (v : Label n) :
    owner f ω (f.place l v) ((f.placed ω).inks.symm i) = (i.2, atRow ω l i v) := by
  change owner f ω (f.place l v) (f.paint ω i.1 i.2) = _
  rw [← strand_atRow f ω l i v, owner_strand]

noncomputable def continueRow (ω : Placement n) (l : Layer) (i i' : Ink n) (z : Label n) :=
  atRow ω l i' (arrive ω l i z)

lemma continueRow_inj (ω : Placement n) (l : Layer) (i i' : Ink n) :
    Function.Injective (continueRow ω l i i') :=
  (atRow_inj ω l i').comp (arrive_inj ω l i)

lemma continueRow_meet (ω : Placement n) (l : Layer) (i i' : Ink n) (z : Label n) :
    arrive ω l i' (continueRow ω l i i' z) = arrive ω l i z := arrive_atRow _ _ _ _

lemma tag_opposite (d : Bool) (c a z : Label n) :
    (tag d c z).1 = !(tag d c a).1 ↔ a.1 ≠ z.1 := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := z
  obtain ⟨b, g⟩ := c
  cases d <;> cases i <;> cases j <;> cases b <;> simp [tag, column]

variable [NeZero n] {P : Finset (Cell n)} {t u w : ℕ}

noncomputable def avoidNext (P : Finset (Cell n)) (t : ℕ) (ω : Placement n)
    (i : Ink n) (e : Layer × Ink n) : Finset (Label n) :=
  univ.filter fun z => continueRow ω e.1 i e.2 z ∈ avoidThree P t e.2.2

lemma Capacity.next (h : Capacity P t u w) (ω : Placement n) (i : Ink n) (e : Layer × Ink n) :
    (avoidNext P t ω i e).card ≤ 3 * (w + 2 * u) := by
  refine le_trans ?_ (h.three e.2.2)
  exact card_le_card_of_injOn _ (fun _ hz => (mem_filter.mp hz).2)
    (continueRow_inj _ _ _ _).injOn

/-- Start or continue one or two walks. The list of continuations can
also be empty for an unrequested edge on an initially marked strand. -/
theorem Capacity.choose (h : Capacity P t u w) (hs : 11 * (w + 2 * u) < n)
    (ω : Placement n) (i : Ink n) (a : Label n)
    (E : Finset (Layer × Ink n)) (he : E.card ≤ 2) :
    ∃ z, a.1 ≠ z.1 ∧ z ∉ avoidSwitch P t i.2 a ∧
      ∀ e ∈ E, continueRow ω e.1 i e.2 z ∉ avoidThree P t e.2.2 := by
  let S := avoidSwitch P t i.2 a ∪ E.biUnion (avoidNext P t ω i)
  have hn : (E.biUnion (avoidNext P t ω i)).card ≤ 2 * (3 * (w + 2 * u)) := calc
    _ ≤ ∑ e ∈ E, (avoidNext P t ω i e).card := card_biUnion_le
    _ ≤ ∑ _ ∈ E, 3 * (w + 2 * u) := sum_le_sum (fun e _ => h.next ω i e)
    _ = E.card * (3 * (w + 2 * u)) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ he
  have hb : S.card ≤ 5 * (w + 2 * u) + 2 * (3 * (w + 2 * u)) :=
    (card_union_le _ _).trans (Nat.add_le_add (h.switch i.2 a) hn)
  have hh : S.card < (half n (!a.1)).card := by rw [half_card]; omega
  obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hh
  obtain ⟨h₁, h₂⟩ := not_or.mp (mt mem_union.mpr hz')
  refine ⟨z, ?_, h₁, fun e he hh => h₂ (mem_biUnion.mpr
    ⟨e, he, mem_filter.mpr ⟨mem_univ _, hh⟩⟩)⟩
  rw [half_mem.mp hz]
  simp

end LinearArboricity.Dense.Template
