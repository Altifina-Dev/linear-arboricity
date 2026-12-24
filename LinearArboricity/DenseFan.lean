import LinearArboricity.DenseAssignAll

/-! The assignment problem for edges between X and the layers. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H : SimpleGraph V} {q m : ℕ} {U X : Finset V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V}
  {a : V → V → Fin q}

noncomputable def targets (H : SimpleGraph V) (X : Finset V) (x : V) :=
  H.neighborFinset x \ X

noncomputable def need (F : Fin q → SimpleGraph V) (T I : Fin q → Finset V)
    (x : V) (i : Fin q) := 2 - ((F i).degree x + weight (T i) (I i) x)

lemma Matchings.capacity (hf : Matchings (interior H X) F T I)
    (hv : Valid H U T I p) (x : V) (i : Fin q) :
    (F i).degree x + weight (T i) (I i) x ≤ 2 := by
  obtain ⟨hd, hz⟩ := hf.2 i x
  by_cases ht : x ∈ T i
  · have hi := disjoint_left.mp (hv.disjoint i) ht
    simp [weight, ht, hi, hz (mem_union_left _ ht)]
  by_cases hi : x ∈ I i
  · simp [weight, ht, hi, hz (mem_union_right _ hi)]
  simp [weight, ht, hi]
  omega

lemma sum_need (hf : Matchings (interior H X) F T I)
    (hv : Valid H U T I p) (hx : X ⊆ U) {x : V} (h : x ∈ X) :
    ∑ i, need F T I x i = (targets H X x).card := by
  have he := hv.wheel x (hx h)
  have hc : degIn H X x + (targets H X x).card = H.degree x := degIn_add_out H X x
  have hsum := hf.1.degree_eq_sum x
  rw [interior_degree H h] at hsum
  unfold need
  rw [sum_tsub_distrib _ (fun i _ => hf.capacity hv x i), sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, ← hsum]
  omega

lemma assign_targets (hf : Matchings (interior H X) F T I)
    (hv : Valid H U T I p) (hx : X ⊆ U) (hm : X.card ≤ m)
    (hq : 4 * m < q) (hl : ∀ x ∈ U, load T I x ≤ m)
    (hs : ∀ i, (T i ∪ I i).card ≤ m)
    (hd : ∀ x ∈ X, 8 * m < H.degree x) :
    ∃ a : V → V → Fin q, Assigned X (targets H X) (need F T I) T I a := by
  refine assign_all (by omega) hm hs ?_ (fun _ h => sum_need hf hv hx h) ?_ ?_
  · intro x _ y hy
    exact hl y (hv.confined ((H.mem_neighborFinset x y).mp (mem_sdiff.mp hy).1).symm)
  · intro x _ i
    exact Nat.sub_le _ _
  · intro x h
    have hc : degIn H X x + (targets H X x).card = H.degree x := degIn_add_out H X x
    have := degIn_le_card H X x
    have := hd x h
    omega

/-- Adjoin all assigned incidences to the internal matchings. -/
def expand (H : SimpleGraph V) (X : Finset V) (F : Fin q → SimpleGraph V)
    (a : V → V → Fin q) (i : Fin q) : SimpleGraph V where
  Adj x y := (F i).Adj x y ∨ H.Adj x y ∧
    ((x ∈ X ∧ y ∉ X ∧ a x y = i) ∨ (y ∈ X ∧ x ∉ X ∧ a y x = i))
  symm _ _ h := h.imp SimpleGraph.Adj.symm (fun h => ⟨h.1.symm, h.2.symm⟩)
  loopless _ h := h.elim (fun h => h.ne rfl) (fun h => h.1.ne rfl)

lemma expand_inside (hf : Matchings (interior H X) F T I)
    (hv : Valid H U T I p) (ha : Assigned X (targets H X) (need F T I) T I a)
    (i : Fin q) {x : V} (hx : x ∈ X) :
    (expand H X F a i).degree x + weight (T i) (I i) x = 2 := by
  let S := (targets H X x).filter (fun y => a x y = i)
  have hdis : Disjoint ((F i).neighborFinset x) S := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    have hxy := ((F i).mem_neighborFinset x y).mp hy
    exact (mem_sdiff.mp (mem_filter.mp hy').1).2 (hf.1.2.1 i hxy).2.2
  have he : (expand H X F a i).neighborFinset x = (F i).neighborFinset x ∪ S := by
    ext y
    simp [expand, S, targets, hx, and_assoc]
  have hs : S.card = 2 - ((F i).degree x + weight (T i) (I i) x) := ha.counts x hx i
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_union_of_disjoint hdis,
    SimpleGraph.card_neighborFinset_eq_degree, hs]
  have := hf.capacity hv x i
  omega

lemma expand_outside (hf : Matchings (interior H X) F T I)
    (ha : Assigned X (targets H X) (need F T I) T I a) (i : Fin q) {y : V} (hy : y ∉ X) :
    (expand H X F a i).degree y ≤ 1 ∧
      (y ∈ T i ∪ I i → (expand H X F a i).degree y = 0) := by
  have he (x) (hx : x ∈ (expand H X F a i).neighborFinset y) :
      x ∈ X ∧ y ∈ targets H X x ∧ a x y = i := by
    have hh := ((expand H X F a i).mem_neighborFinset y x).mp hx
    rcases hh with h | ⟨h, h'⟩
    · exact False.elim (hy (hf.1.2.1 i h).2.1)
    · obtain ⟨hx, _, hi⟩ := h'.resolve_left (fun h => hy h.1)
      exact ⟨hx, mem_sdiff.mpr ⟨(H.mem_neighborFinset x y).mpr h.symm, hy⟩, hi⟩
  constructor
  · apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨hx, hx', hx''⟩ := he x hx
    obtain ⟨hz, hz', hz''⟩ := he z hz
    exact ha.unique x hx z hz y hx' hz' (hx''.trans hz''.symm)
  · intro h
    apply Nat.eq_zero_of_not_pos
    intro hpos
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    obtain ⟨hx, hx', hi⟩ := he x hx
    exact ha.safe x hx y hx' (hi.symm ▸ h)

end LinearArboricity.Dense
