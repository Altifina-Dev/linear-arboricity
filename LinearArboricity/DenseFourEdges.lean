import LinearArboricity.DenseFourParity

/-! Edges in each of the three colors on the four-step interval.
The changed edges in the primary color transpose exactly the two
chosen rows. In its auxiliary color the same two rows exchange. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q n m : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {P W X : Finset (Cell n)} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {g : Job n → Label n}
    {C D : Allocation q n} {t : ℕ} {s : Pivot n} {b : StrandID n} {d e : Bool}
    {z z' a r c : Label n} {k : Fin 21} {j : Batch} {R : Finset (Label n)}
    {μ δ : ℝ} {p : Fin q → V → V}

def auxInk (b : StrandID n) (r : Label n) := auxiliary b.2.1 b.2.2 r

noncomputable def auxPaint (b : StrandID n) (r : Label n) (f : Frame U q n) (ω : Placement n) :=
  f.paint ω b.1 (auxInk b r)

omit [Fintype V] [NeZero n] in
lemma auxPaint_ne (b : StrandID n) (r : Label n) (f : Frame U q n) (ω : Placement n) :
    auxPaint b r f ω ≠ b.paint f ω := fun hh => auxiliary_ne _ _ _ (paint_inj hh).2

omit [NeZero n] [Fintype V] in
lemma switch_class (hs : s ∈ switchedSet b d z z' k) (f : Frame U q n) (ω : Placement n) :
    (s.paint f ω = b.paint f ω ∧ (s.2.2.2 = b.2.2 ∨ s.2.2.2 = stepRow d z z' k)) ∨
    (s.paint f ω = auxPaint b (stepRow d z z' k) f ω ∧
      (s.2.2.2 = b.2.2 ∨ s.2.2.2 = stepRow d z z' k)) := by
  simp only [switchedSet, Pivot.square, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · exact Or.inl ⟨rfl, Or.inr rfl⟩
  · right
    refine ⟨rfl, ?_⟩
    simp only [Pivot.cross]
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  · right
    refine ⟨rfl, ?_⟩
    simp only [Pivot.cross]
    split <;> first | exact Or.inl rfl | exact Or.inr rfl

omit [NeZero n] in
lemma step_choice (d : Bool) (z z' : Label n) (k : Fin 21) :
    stepRow d z z' k = z ∨ stepRow d z z' k = z' := by
  unfold stepRow
  split <;> simp

namespace Selection

variable (h : Selection H f T I F ω g W X t C b d z z')
include h

lemma aux_inj (ha : a = z ∨ a = z') (hr : r = z ∨ r = z')
    (he : auxPaint b a f ω = auxPaint b r f ω) : a = r := by
  have hh (u) (hu : u = z ∨ u = z') : crossFirst b.2.1 b.2.2 u = auxInk b u := by
    rcases hu with rfl | rfl
    · exact (cross_colors _ h.rows.halves.1).1
    · exact (cross_colors _ h.rows.halves.2).1
  apply crossFirst_inj b.2.1 b.2.2
  rw [hh _ ha, hh _ hr]
  exact (paint_inj he).2

lemma aux_unmarked (hr : r = z ∨ r = z') (ha : a ∈ ({b.2.2, r} : Finset _)) :
    (auxInk b r, a) ∉ X := by
  have hp : b.2.2.1 ≠ r.1 := by
    rcases hr with rfl | rfl
    · exact h.rows.halves.1
    · exact h.rows.halves.2
  have hf : Disjoint (five b.2.1 b.2.2 r) X := by
    rcases hr with rfl | rfl
    · exact five_fresh h.rows.first
    · exact five_fresh h.rows.second
  apply disjoint_left.mp hf
  obtain ⟨hl, hu⟩ := cross_colors b.2.1 hp
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact mem_insert.mpr (Or.inl (Prod.ext hl.symm rfl))
  · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (Prod.ext hu.symm rfl)))

omit h [Fintype V] [NeZero n] in
lemma main_sub (hs : s ∈ switchSet b d z z') (hi : s.paint f ω = b.paint f ω) :
    s.2.2.2 ∈ ({b.2.2, z, z'} : Finset _) := by
  rcases switch_class (mem_switchSet.mp hs).2 f ω with ⟨_, hh⟩ | ⟨he, _⟩
  · rw [mem_insert, mem_insert, mem_singleton]
    exact hh.imp_right (fun he => (step_choice d z z' s.2.1).imp (he.trans ·) (he.trans ·))
  exact (auxPaint_ne _ _ f ω (he.symm.trans hi)).elim

lemma aux_sub (hr : r = z ∨ r = z') (hs : s ∈ switchSet b d z z')
    (hi : s.paint f ω = auxPaint b r f ω) :
    s.2.2.2 ∈ ({b.2.2, r} : Finset _) := by
  rcases switch_class (mem_switchSet.mp hs).2 f ω with ⟨he, _⟩ | ⟨he, hh⟩
  · exact (auxPaint_ne _ _ _ _ (hi.symm.trans he)).elim
  rw [h.aux_inj (step_choice _ _ _ _) hr (he.symm.trans hi)] at hh
  rwa [mem_insert, mem_singleton]

lemma fresh_step (hfree : OriginalOnFree H f ω C X)
    (hs : s ∈ switchedSet b d z z' k) (hk : StrandID.band d k) :
    (joined H f T I F ω g (four f ω C b d z z')
      ((localSwap f ω b d z z' k).assign s)).Adj (s.vertex f ω false) (s.vertex f ω true) := by
  have hh : s ∈ switchSet b d z z' := mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩, hs⟩
  exact Or.inr ⟨s, (h.original hfree hh).1, four_of_mem hs hk, false, rfl, rfl⟩

lemma fresh_main (hfree : OriginalOnFree H f ω C X) (hk : StrandID.band d k)
    (he : stepRow d z z' k = r) (e : Bool) :
    (joined H f T I F ω g (four f ω C b d z z') (b.paint f ω)).Adj
      (strand f ω b.1 b.2.1 b.2.2 (level k e)) (strand f ω b.1 b.2.1 r (level k (!e))) := by
  subst r
  let s := b.pivot k
  let u := stepRow d z z' k
  have ho : s.row.1 ≠ u.1 := h.opposite_row k
  have hs : s.cross u e ∈ switchedSet b d z z' k := by
    change s.cross u e ∈ s.square u
    cases e <;> simp [Pivot.square]
  have hh := h.fresh_step hfree hs hk
  unfold localSwap at hh
  rw [Pivot.swap_cross ho] at hh
  change _root_.SimpleGraph.Adj _ (s.vertex f ω e) ((s.other u).vertex f ω (!e))
  rw [← Pivot.cross_start ho, ← Pivot.cross_end ho]
  cases e
  · exact hh
  · exact hh.symm

lemma fresh_aux (hfree : OriginalOnFree H f ω C X) (hk : StrandID.band d k)
    (he : stepRow d z z' k = r) :
    (joined H f T I F ω g (four f ω C b d z z') (auxPaint b r f ω)).Adj
      (strand f ω b.1 (auxInk b r) b.2.2 k.castSucc) (strand f ω b.1 (auxInk b r) r k.succ) ∧
    (joined H f T I F ω g (four f ω C b d z z') (auxPaint b r f ω)).Adj
      (strand f ω b.1 (auxInk b r) r k.castSucc) (strand f ω b.1 (auxInk b r) b.2.2 k.succ) := by
  have ho : b.2.2.1 ≠ r.1 := he ▸ h.opposite_row k
  have hs : (b.pivot k).other r ∈ switchedSet b d z z' k := by
    simp [switchedSet, he, Pivot.square]
  have hl := h.fresh_step hfree (contains_center _ _ _ _ k) hk
  have hr := h.fresh_step hfree hs hk
  unfold localSwap at hl hr
  rw [Pivot.swap_center, he] at hl
  rw [he, Pivot.swap_other] at hr
  have hh :
      (joined H f T I F ω g (four f ω C b d z z') (auxPaint b r f ω)).Adj
        (strand f ω b.1 b.2.1 b.2.2 k.castSucc) (strand f ω b.1 b.2.1 b.2.2 k.succ) ∧
      (joined H f T I F ω g (four f ω C b d z z') (auxPaint b r f ω)).Adj
        (strand f ω b.1 b.2.1 r k.castSucc) (strand f ω b.1 b.2.1 r k.succ) := ⟨hl, hr⟩
  have ha : column (auxInk b r) b.2.2 = column b.2.1 r := by
    simp [auxInk, ← (cross_colors b.2.1 ho).1]
  have hb : column (auxInk b r) r = column b.2.1 b.2.2 := by
    simp [auxInk, ← (cross_colors b.2.1 ho).2]
  cases hk' : parity k.castSucc <;>
    simp [strand, parity_succ, hk', tag, ha, hb] at hh ⊢
  · exact hh
  · exact hh.symm

lemma unchanged_main (hfree : OriginalOnFree H f ω C X)
    (hr : r = z ∨ r = z') (hn : stepRow d z z' k ≠ r) :
    StrandID.Intact (b.1, b.2.1, r) H f ω (four f ω C b d z z') k := by
  let u : StrandID n := (b.1, b.2.1, r)
  have hc : u.2 ∉ X ∧ b.2.2.1 ≠ r.1 := by
    rcases hr with rfl | rfl
    · exact ⟨switch_free h.rows.first, h.rows.halves.1⟩
    · exact ⟨switch_free h.rows.second, h.rows.halves.2⟩
  have hh : u.pivot k ∉ switchSet b d z z' := by
    intro he
    rcases switch_class (mem_switchSet.mp he).2 f ω with ⟨_, ha | ha⟩ | ⟨he, _⟩
    · exact hc.2 (congrArg Prod.fst ha.symm)
    · exact hn ha.symm
    · exact auxPaint_ne _ _ _ _ he.symm
  have hp := hfree u hc.1 k
  change u.Intact _ _ _ _ _
  exact ⟨hp.1, by rw [four, if_neg hh, hp.2]⟩

lemma unchanged_aux (hfree : OriginalOnFree H f ω C X)
    (hr : r = z ∨ r = z') (ha : a ∈ ({b.2.2, r} : Finset _)) (hn : stepRow d z z' k ≠ r) :
    StrandID.Intact (b.1, auxInk b r, a) H f ω (four f ω C b d z z') k := by
  let u : StrandID n := (b.1, auxInk b r, a)
  have hh : u.pivot k ∉ switchSet b d z z' := by
    intro he
    rcases switch_class (mem_switchSet.mp he).2 f ω with ⟨he, _⟩ | ⟨he, _⟩
    · exact auxPaint_ne b r f ω he
    · exact hn (h.aux_inj (step_choice _ _ _ _) hr he.symm)
  have hp := hfree u (h.aux_unmarked hr ha) k
  change u.Intact _ _ _ _ _
  exact ⟨hp.1, by rw [four, if_neg hh, hp.2]⟩

end Selection

end LinearArboricity.Dense.Template
