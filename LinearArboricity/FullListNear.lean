import LinearArboricity.FullListWeighted

/-! Neighbor counts with multiplicity. For a fixed end x, keep the label
of each neighbor. One path changes at most four contributions because
each of its two ends occurs with x in at most two triples. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {n r : ℕ} {M : SimpleGraph V}
    {A T : Fin n → SimpleGraph V} {w : Link V n → ℝ} {C : I → Finset (Point V n)}
    {m : I → ℝ} {h μ : ℝ} {z : Draw V r}

noncomputable def near (T : Fin n → SimpleGraph V) (x : V) :=
  univ.filter fun p : Fin n × V ↦ (T p.1).Adj x p.2

lemma near_card (T : Fin n → SimpleGraph V) (x : V) :
    (near T x).card = ∑ j, (T j).degree x := by
  have he (j) : (T j).degree x = (univ.filter fun y ↦ (T j).Adj x y).card := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp
  simp_rw [he]
  simp only [near,card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]

lemma Weighted.near_pair (a : Weighted A w C m h μ) (ht : ∀ j, T j ≤ A j) (x y : V) :
    ((near T x).filter fun p ↦ p.2 = y).card ≤ 2 := by
  by_cases hn : x = y
  · have hh : (near T x).filter (fun p ↦ p.2 = y) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      obtain ⟨h,hp⟩ := mem_filter.mp hp
      exact (mem_filter.mp h).2.ne (hn.trans hp.symm)
    simp [hh]
  refine le_trans ?_ (a.pairs ht (.inr x) (.inr y) (by simp [hn]))
  refine card_le_card_of_injOn (fun p ↦ (p.1,s(x,p.2))) ?_ ?_
  · intro p hp
    obtain ⟨he,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_triples.mpr (mem_filter.mp he).2,
      path_mem.mpr (Sym2.mem_mk_left _ _),path_mem.mpr (hp ▸ Sym2.mem_mk_right _ _)⟩
  · intro p hp q hq he
    have hfirst : p.1 = q.1 := (Prod.mk.inj he).1
    exact Prod.ext hfirst ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

noncomputable def nearby (M : SimpleGraph V) (T : Fin n → SimpleGraph V) (x : V) (k : Sym2 V) :=
  (univ.filter fun y ↦ key M y = k).biUnion fun y ↦ (near T x).filter fun p ↦ p.2 = y

lemma Weighted.nearby_card (a : Weighted A w C m h μ) (ht : ∀ j, T j ≤ A j)
    (M : SimpleGraph V) (x : V) (k : Sym2 V) :
    (nearby M T x k).card ≤ 4 := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _y ∈ univ.filter (fun y ↦ key M y = k), 2 := sum_le_sum fun y _ ↦ a.near_pair ht x y
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; have := key_card M k; omega

noncomputable def tally (M : SimpleGraph V) (T : Fin n → SimpleGraph V)
    (i : Row V n r) : Draw V r → ℝ :=
  match i with
  | .inl j => Ranks.count M T (.inl j)
  | .inr p => tests (near T p.1) (fun z e ↦ state M z e.2 = p.2)

lemma tally_reads (M : SimpleGraph V) (T : Fin n → SimpleGraph V) (i : Row V n r) :
    Reads (tally M T i) (Ranks.read M T i) := by
  cases i with
  | inl j => exact count_reads M T (.inl j)
  | inr p =>
    apply tests_reads
    intro z z' hz e he
    have hh : e.2 ∈ around T p.1 := around_mem.mpr ⟨e.1,(mem_filter.mp he).2⟩
    unfold state
    rw [hz _ (mem_image_of_mem _ hh)]

lemma Weighted.tally_changes (a : Weighted A w C m h μ) (ht : ∀ j, T j ≤ A j)
    (M : SimpleGraph V) (i : Row V n r) : Changes (tally M T i) (Ranks.read M T i) (fun _ ↦ 4) := by
  cases i with
  | inl j => exact Ranks.count_changes M T (a.label_bound ht) (.inl j)
  | inr p =>
    apply tests_changes _ _ _ (nearby M T p.1) 4 (a.nearby_card ht M p.1)
    intro k z z' h e he ho
    have hk : key M e.2 ≠ k := fun heq ↦ ho (mem_biUnion.mpr
      ⟨e.2,mem_filter.mpr ⟨mem_univ _,heq⟩,mem_filter.mpr ⟨he,rfl⟩⟩)
    unfold state
    rw [h _ hk]

lemma tally_mean (M : SimpleGraph V) (hr : 0 < r)
    (T : Fin n → SimpleGraph V) (x : V) (s : State r) :
    mean (weight (fun _ : Sym2 V ↦ mass r)) (tally M T (.inr (x,s))) =
      (near T x).card * (1 / (2 * r)) := by
  apply tests_mean
  intro e _
  have he := mean_one_state hr (key M e.2) (orient M e.2 r) s
  refine Eq.trans (congrArg (mean _) ?_) he
  funext z
  change (@ite ℝ (state M z e.2 = s) (Classical.propDecidable _) 1 0) =
    (if state M z e.2 = s then 1 else 0)
  by_cases h : state M z e.2 = s <;> simp [h]

lemma near_eq (M : SimpleGraph V) (T : Fin n → SimpleGraph V) (z : Draw V r)
    (x : V) {b : State r} (hb : Next (state M z x) b) :
    ((near (ranked M T z) x).card : ℝ) = tally M T (.inr (x,b)) z := by
  letI : DecidableEq (State r) := fun _ _ ↦ Classical.propDecidable _
  have he : near (ranked M T z) x =
      (near T x).filter (fun e ↦ state M z e.2 = b) := by
    ext e
    constructor
    · intro hy
      obtain ⟨_,hj⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj.1⟩,next_unique hj.2 hb⟩
    · intro hy
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h₁).2,by rwa [h₂]⟩
  rw [he]
  rfl

end LinearArboricity.Cycles.StageRanks
