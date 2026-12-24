import LinearArboricity.WaitingBetween

/-! A segment can meet only two edges per passage beyond those that
have a short return. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open Sequence

variable {V A I : Type*} [Fintype V] {G : SimpleGraph V} {h : ℕ} {R : Finset (Sym2 V)}
    {large : V → Prop} {T : SegmentTest V h} {a : Sym2 V → V} {π : Continuation V A}
    {Q : Sequence G} {x : V → A}

noncomputable def misses (R : Finset (Sym2 V)) (Q : Sequence G)
    (a : Sym2 V → V) (S : Finset V) :=
  R.filter fun e => Q.hit e ∧ a e ∉ S

lemma Passage.misses_two (p : Passage large R h Q π x) (t : Oriented large R T a) :
    (misses R Q a (T.hits G π x)).card ≤ 2 := by
  let B := (range Q.len).filter fun i => Q.edge i ∈ R
  by_cases hb : B.Nonempty
  · let j := B.min' hb
    let k := B.max' hb
    have hj : j ∈ B := min'_mem B hb
    have hk : k ∈ B := max'_mem B hb
    refine le_trans (card_le_card ?_) (card_le_two (a := Q.edge j) (b := Q.edge k))
    intro e he
    obtain ⟨he,⟨i,hi,rfl⟩,hne⟩ := mem_filter.mp he
    have hh : i ∈ B := mem_filter.mpr ⟨mem_range.mpr hi,he⟩
    rcases (show j ≤ i from min'_le B i hh).eq_or_lt with h'|h'
    · exact mem_insert.mpr (.inl (congrArg Q.edge h'.symm))
    rcases (show i ≤ k from le_max' B i hh).eq_or_lt with h''|h''
    · exact mem_insert.mpr (.inr (mem_singleton.mpr (congrArg Q.edge h'')))
    exact False.elim (hne (p.between t h' h'' (mem_range.mp (mem_filter.mp hk).1)
      he (mem_filter.mp hj).2 (mem_filter.mp hk).2))
  · have hh : misses R Q a (T.hits G π x) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro e he
      obtain ⟨he,⟨i,hi,rfl⟩,_⟩ := mem_filter.mp he
      exact hb ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,he⟩⟩
    simp [hh]

theorem passage_count (t : Oriented large R T a) (F : Finset I) (q : I → Sequence G)
    (hp : ∀ i ∈ F, Passage large R h (q i) π x)
    (hc : ∀ e ∈ R, ∃ i ∈ F, (q i).hit e) :
    R.card ≤ (T.hits G π x).card + 2*F.card := by
  let S := T.hits G π x
  let B := R.filter fun e => a e ∈ S
  let W := fun i => misses R (q i) a S
  have hb : B.card ≤ S.card :=
    card_le_card_of_injOn a (fun _ he => (mem_filter.mp he).2)
      (fun _ he _ hf => t.inj (mem_filter.mp he).1 (mem_filter.mp hf).1)
  have hw : (F.biUnion W).card ≤ 2*F.card := by
    refine card_biUnion_le.trans ?_
    have hh := sum_le_sum (s := F) (fun i hi => (hp i hi).misses_two t)
    simpa [mul_comm,W,S] using hh
  have hh : R ⊆ B ∪ F.biUnion W := by
    intro e he
    by_cases h : a e ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
    obtain ⟨i,hi,h'⟩ := hc e he
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨he,h',h⟩⟩)
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add hb hw))

theorem few_edges (t : Oriented large R T a) (F : Finset I) (q : I → Sequence G)
    (hp : ∀ i ∈ F, Passage large R h (q i) π x)
    (hc : ∀ e ∈ R, ∃ i ∈ F, (q i).hit e)
    (hu : ¬ T.crowded G π x) (hf : 100*F.card ≤ h) :
    2*R.card < h := by
  have hh := passage_count t F q hp hc
  unfold SegmentTest.crowded at hu
  omega

end LinearArboricity.Terminal
