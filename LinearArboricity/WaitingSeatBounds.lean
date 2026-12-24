import LinearArboricity.WaitingSeatReady

/-! The two tag influence bounds for test scheduling. We count set
aside tags together with all other unconstrained positions. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free.Slots
open Scale Transfer Sequence Directions Trace Signs LocalLemma Sampling Links

universe u

variable {V A H : Type u} {J I : Type*} [Fintype V] [Fintype A] [Fintype H]
    [Fintype I] {G : SimpleGraph V} {s : Sym2 V → Bool}
    {d K k : ℕ} {S : Slots G s} {y : V → Bool} {pos : I → Position V A}
    {node : I → Option H} {coeff : I → Bool} {P : H → J} {w : J → ℝ}
    {label : Piece V A → Label (Piece V A)} {sign : Piece V A → Bool}

namespace Ready

variable (h : Ready S y pos node coeff P w k d label sign)

include h

lemma large (T : Finset I) (hn : ∀ i ∈ T, node i = none) (f : Label (Piece V A)) :
    (T.filter fun i => S.tag y label (pos i) = f).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (h.plan.free f)
  intro i hi
  obtain ⟨hi,hf⟩ := mem_filter.mp hi
  simp only [mem_filter]
  exact ⟨mem_univ _,hn i hi,hf⟩

lemma small (T : Finset I) (v : H) (hn : ∀ i ∈ T, node i = none ∨ node i = some v)
    (f : Label (Piece V A)) :
    ((T.filter fun i => S.tag y label (pos i) = f).card:ℝ) ≤ L2 d ^ 600 + 2 := by
  let L := (atHub node v).filter fun i => S.tag y label (pos i) = f
  let R := univ.filter fun i => node i = none ∧ S.tag y label (pos i) = f
  have he : T.filter (fun i => S.tag y label (pos i) = f) ⊆ L ∪ R := by
    intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    rcases hn i hi with hi|hi
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hi,hf⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,hf⟩)
  have hr : R.card ≤ 2 := by
    refine le_trans (card_le_card ?_) (h.plan.free f)
    intro i hi
    simp only [R,mem_filter,targetKey,tag] at hi ⊢
    exact hi
  have hc : (R.card:ℝ) ≤ 2 := by exact_mod_cast hr
  refine (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le L R))).trans ?_
  rw [Nat.cast_add]
  refine add_le_add (le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.plan.localSize f v)) hc
  intro i hi
  simp only [L,mem_filter,targetKey,tag] at hi ⊢
  exact hi

lemma across (T : Finset I) (U : Finset H)
    (hn : ∀ i ∈ T, node i = none ∨ ∃ v ∈ U, node i = some v)
    (hs : Links.SeparatedBy node (S.targetKey y pos) U)
    (f : Label (Piece V A)) :
    ((T.filter fun i => S.tag y label (pos i) = f).card:ℝ) ≤ L2 d ^ 600 + 2 := by
  let L := univ.filter fun i => (∃ v ∈ U, node i = some v) ∧ S.tag y label (pos i) = f
  let R := T.filter fun i => node i = none
  let R' := R.filter fun i => S.tag y label (pos i) = f
  have he : T.filter (fun i => S.tag y label (pos i) = f) ⊆ L ∪ R' := by
    intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    rcases hn i hi with hi'|hi'
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hi'⟩,hf⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hi',hf⟩)
  have hc : (R'.card:ℝ) ≤ 2 := by
    exact_mod_cast h.large R (fun i hi => (mem_filter.mp hi).2) f
  refine (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le L R'))).trans ?_
  rw [Nat.cast_add]
  refine add_le_add (le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.plan.familySize f U hs)) hc
  intro i hi
  simp only [L,mem_filter,targetKey,tag] at hi ⊢
  exact hi

lemma all (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (f : Label (Piece V A)) :
    (univ.filter fun i => S.tag y label (pos i) = f).card ≤ d^K := by
  let T := univ.filter fun e => label e = f
  let B := fun e => univ.filter fun i => S.key y (pos i).1 = e
  have he : univ.filter (fun i => S.tag y label (pos i) = f) ⊆ T.biUnion B := by
    intro i hi
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hh := sum_le_sum (s := T) fun e _ => h.capacity e
  rw [sum_const,smul_eq_mul] at hh
  have ht := hd.cover.degree
  have hp : 0 < d := by omega
  have hs : T.card ≤ 2*blockSize d 100^2+6*d^3+1 := by
    refine le_trans (card_le_card ?_) (h.plan.size f)
    intro i hi
    simp only [T,mem_filter] at hi ⊢
    exact hi
  have ha : 2 ≤ 2*d^(r0*12) := by
    simpa using Nat.mul_le_mul_left 2 (show 1 ≤ d^(r0*12) from pow_pos hp _)
  exact (card_le_card he).trans (card_biUnion_le.trans
    (hh.trans ((Nat.mul_le_mul hs ha).trans
      ((Nat.le_succ _).trans (cost_polynomial hd hk)))))

end Ready
end LinearArboricity.Terminal.Free.Slots
