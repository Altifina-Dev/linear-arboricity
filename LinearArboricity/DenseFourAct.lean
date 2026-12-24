import LinearArboricity.DenseMergeStage

/-! The four actual changes of colors on the selected interval.
Each step uses its own disjoint square, with the two partner rows
alternating. All four entries had their original colors. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {W X : Finset (Cell n)} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {g : Job n → Label n}
    {C : Allocation q n} {t : ℕ} {s : Pivot n} {b : StrandID n} {d : Bool}
    {z z' : Label n} {k : Fin 21}

def stepRow (d : Bool) (z z' : Label n) (k : Fin 21) :=
  if parity k.castSucc = d then z else z'

def switchedSet (b : StrandID n) (d : Bool) (z z' : Label n) (k : Fin 21) :=
  (b.pivot k).square (stepRow d z z' k)

noncomputable def interval (d : Bool) : Finset (Fin 21) := univ.filter (StrandID.band d)

noncomputable def switchSet (b : StrandID n) (d : Bool) (z z' : Label n) :=
  (interval d).biUnion (switchedSet b d z z')

noncomputable def localSwap (f : Frame U q n) (ω : Placement n)
    (b : StrandID n) (d : Bool) (z z' : Label n) (k : Fin 21) :=
  (b.pivot k).swap (stepRow d z z' k) f ω (fun _ => b.paint f ω)

noncomputable def four (f : Frame U q n) (ω : Placement n) (C : Allocation q n)
    (b : StrandID n) (d : Bool) (z z' : Label n) : Allocation q n := fun s =>
  if s ∈ switchSet b d z z' then (localSwap f ω b d z z' s.2.1).assign s else C s

omit [NeZero n] in
lemma switched_step (h : s ∈ switchedSet b d z z' k) : s.2.1 = k :=
  Pivot.same_step h

omit [NeZero n] in
lemma mem_switchSet : s ∈ switchSet b d z z' ↔
    StrandID.band d s.2.1 ∧ s ∈ switchedSet b d z z' s.2.1 := by
  constructor
  · intro hs
    obtain ⟨k, hk, hs⟩ := mem_biUnion.mp hs
    rw [switched_step hs]
    exact ⟨(mem_filter.mp hk).2, hs⟩
  · rintro ⟨hk, hs⟩
    exact mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, hk⟩, hs⟩

omit [NeZero n] [Fintype V] in
lemma four_of_mem (hs : s ∈ switchedSet b d z z' k) (hk : StrandID.band d k) :
    four f ω C b d z z' s = (localSwap f ω b d z z' k).assign s := by
  have hh : s ∈ switchSet b d z z' := mem_biUnion.mpr
    ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩, hs⟩
  rw [four, if_pos hh, switched_step hs]

omit [NeZero n] in
lemma switched_disjoint (b : StrandID n) (d : Bool) (z z' : Label n) :
    (interval d).toSet.PairwiseDisjoint (switchedSet b d z z') := by
  intro k _ l _ hn
  exact disjoint_left.mpr fun _ hk hl => hn ((switched_step hk).symm.trans (switched_step hl))

namespace Selection

variable (h : Selection H f T I F ω g W X t C b d z z')
include h

lemma opposite_row (k : Fin 21) : b.2.2.1 ≠ (stepRow d z z' k).1 := by
  unfold stepRow
  split
  · exact h.rows.halves.1
  · exact h.rows.halves.2

lemma size_reserved (hs : s ∈ switchSet b d z z') :
    s.id = b ∨ s.2.2 ∈ mergeMarks (b.opening d) z z' \ X := by
  obtain ⟨_, he⟩ := mem_switchSet.mp hs
  rcases Pivot.square_mem (s := b.pivot s.2.1) (h.opposite_row s.2.1) he with h₁ | ⟨_, hh⟩
  · exact Or.inl (congrArg Pivot.id h₁)
  right
  unfold stepRow at hh
  split at hh
  · exact mem_sdiff.mpr ⟨mem_union_left _ hh, disjoint_left.mp (five_fresh h.rows.first) hh⟩
  · exact mem_sdiff.mpr ⟨mem_union_right _ hh, disjoint_left.mp (five_fresh h.rows.second) hh⟩

lemma original (hfree : OriginalOnFree H f ω C X) (hs : s ∈ switchSet b d z z') :
    s.present H f ω ∧ C s = s.paint f ω := by
  rcases h.size_reserved hs with he | he
  · have hh := h.run s.2.1 (mem_switchSet.mp hs).1
    rw [← he] at hh
    exact hh
  exact hfree s.id (mem_sdiff.mp he).2 s.2.1

lemma preserved (hfree : OriginalOnFree H f ω C X) (s : Pivot n) (hn : C s ≠ s.paint f ω) :
    four f ω C b d z z' s ≠ s.paint f ω := by
  rw [four, if_neg (show s ∉ switchSet b d z z' from fun he => hn (h.original hfree he).2)]
  exact hn

lemma free (hw : W ⊆ X) (hfree : OriginalOnFree H f ω C X) :
    OriginalOnFree H f ω (four f ω C b d z z') (X ∪ mergeMarks (b.opening d) z z') := by
  intro a ha k
  have hn : a.pivot k ∉ switchSet b d z z' := by
    intro he
    rcases h.size_reserved he with he | he
    · change a = b at he
      subst a
      exact ha (mem_union_left _ (hw h.reserved))
    exact ha (mem_union_right _ (mem_sdiff.mp he).1)
  have hc := hfree a (fun h => ha (mem_union_left _ h)) k
  exact ⟨hc.1, by rw [four, if_neg hn, hc.2]⟩

end Selection

end LinearArboricity.Dense.Template

/-! No change in degrees in the four switches. We measure the
difference on each square, and each square has zero effect. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {W X : Finset (Cell n)} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {g : Job n → Label n}
    {C : Allocation q n} {t : ℕ} {s : Pivot n} {b : StrandID n} {d : Bool}
    {z z' : Label n} {k : Fin 21}

omit [NeZero n] in
lemma contains_center (b : StrandID n) (d : Bool) (z z' : Label n) (k : Fin 21) :
    b.pivot k ∈ switchedSet b d z z' k := mem_insert_self _ _

omit [NeZero n] [Fintype V] in
lemma four_center (hk : StrandID.band d k) :
    four f ω C b d z z' (b.pivot k) =
      (b.pivot k).swapPaint (stepRow d z z' k) f ω := by
  rw [four_of_mem (contains_center _ _ _ _ _) hk, localSwap, Pivot.swap_center]

omit [NeZero n] [Fintype V] in
lemma four_spend (b : StrandID n) (d : Bool) (z z' : Label n) :
    four f ω C b d z z' (b.opening d) ≠ (b.opening d).paint f ω := by
  have hh : StrandID.band d (openingStep d) := by cases d <;> norm_num [StrandID.band, openingStep]
  rw [StrandID.opening, four_center hh]
  exact Pivot.swap_ne _ _ _ _

namespace Selection

variable (h : Selection H f T I F ω g W X t C b d z z')
include h

lemma local_zero (k : Fin 21) (p : V → Fin q → ℤ) :
    (localSwap f ω b d z z' k).effect f ω p = 0 := by
  have hh : (b.pivot k).row.1 ≠ (stepRow d z z' k).1 := h.opposite_row k
  change ((b.pivot k).swap (stepRow d z z' k) f ω
    (fun _ => (b.pivot k).paint f ω)).effect _ _ _ = _
  rw [Pivot.swap_effect hh, Pivot.shift_self, Pivot.shift_self, zero_add]

lemma zero (hfree : OriginalOnFree H f ω C X) (p : V → Fin q → ℤ) :
    ∑ s ∈ presentPivots H f ω,
      (gain f ω p s (four f ω C b d z z' s) - gain f ω p s (C s)) = 0 := by
  have hsub : switchSet b d z z' ⊆ presentPivots H f ω :=
    fun s hs => mem_presentPivots.mpr (h.original hfree hs).1
  rw [← sum_subset hsub (by
    intro s _ hn
    rw [four, if_neg hn, sub_self]), switchSet, sum_biUnion (switched_disjoint _ _ _ _)]
  refine sum_eq_zero fun k hk => ?_
  refine Eq.trans ?_ (h.local_zero k p)
  apply sum_congr (show switchedSet b d z z' k = (localSwap f ω b d z z' k).domain from rfl)
  intro s hs
  have hh : s ∈ switchSet b d z z' := mem_biUnion.mpr ⟨k, hk, hs⟩
  rw [four_of_mem hs (mem_filter.mp hk).2, (h.original hfree hh).2, gain_original, sub_zero]

theorem fixed (hc : Nat.Coprime n 30) (hfree : OriginalOnFree H f ω C X)
    (hd : FixedDegrees H f T I F ω g C) : FixedDegrees H f T I F ω g (four f ω C b d z z') := by
  intro x i
  have hh := h.zero hfree (testAt x i)
  rw [sum_sub_distrib, ← degree_difference hc, ← degree_difference hc, hd] at hh
  omega

end Selection

end LinearArboricity.Dense.Template
